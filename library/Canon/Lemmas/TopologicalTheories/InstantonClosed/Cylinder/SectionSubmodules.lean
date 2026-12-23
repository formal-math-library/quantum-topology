/-
The sections over the cylinder as linear spaces on which the operators are linear.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge

/-!
# The spaces of sections

The decaying sections and the sections on which orientations are taken are linear subspaces of
the paths of pairs, the forms that evaluate at a point are linear and separate paths, and along a
path of connections the linearised operator and its deformations are linear on smooth paths.

## Main results

* `FarTopology.InstantonClosed.Cylinder.smoothPaths`: the smooth imaginary paths of pairs.
* `FarTopology.InstantonClosed.Cylinder.sectionsSubmodule`: the decaying sections.
* `FarTopology.InstantonClosed.Cylinder.orientationSubmodule`: the orientation sections.
* `FarTopology.InstantonClosed.Cylinder.isLinearMap_pathOperator`: linearity of the operators.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

variable (M) in
/-- The paths of pairs that are smooth on the cylinder and imaginary. -/
def smoothPaths : Submodule ℝ (PairPath M) where
  carrier := {u | IsSmoothPairPath u ∧
    ∀ t x, ((u t).1 x).re = 0 ∧ ∀ a, ((u t).2 a x).re = 0}
  zero_mem' := ⟨⟨contMDiff_const, fun _ => contMDiff_const⟩, by simp⟩
  add_mem' {u v} hu hv := ⟨⟨hu.1.1.add hv.1.1, fun a => (hu.1.2 a).add (hv.1.2 a)⟩, fun t x =>
    ⟨by simp [(hu.2 t x).1, (hv.2 t x).1], fun a => by simp [(hu.2 t x).2 a, (hv.2 t x).2 a]⟩⟩
  smul_mem' c u hu := ⟨⟨(contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu.1.1,
      fun a => (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul (hu.1.2 a)⟩,
    fun t x => ⟨by simp [(hu.2 t x).1], fun a => by simp [(hu.2 t x).2 a]⟩⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slices of a smooth path are smooth pairs. -/
theorem isSmoothPair_slice {u : PairPath M} (hu : u ∈ smoothPaths M) (t : ℝ) :
    IsSmoothPair (u t) :=
  ⟨contMDiff_slice (F := fun t => (u t).1) hu.1.1 t, fun x => (hu.2 t x).1,
    fun a => ⟨contMDiff_slice (F := fun t => (u t).2 a) (hu.1.2 a) t, fun x => (hu.2 t x).2 a⟩⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time is additive on smooth paths. -/
theorem timeDeriv_add {u v : PairPath M} (hu : IsSmoothPairPath u) (hv : IsSmoothPairPath v) :
    timeDeriv (u + v) = timeDeriv u + timeDeriv v := by
  have h : ∀ {F G : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → IsSmoothFamily G → ∀ t x,
      deriv (fun s => F s x + G s x) t = deriv (fun s => F s x) t + deriv (fun s => G s x) t :=
    fun hF hG t x => deriv_add ((contDiff_time hF x).differentiable (by simp) t)
      ((contDiff_time hG x).differentiable (by simp) t)
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact h hu.1 hv.1 t x
  · exact h (hu.2 a) (hv.2 a) t x

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The derivative in time is homogeneous. -/
theorem timeDeriv_smul (c : ℝ) (u : PairPath M) : timeDeriv (c • u) = c • timeDeriv u := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    exact deriv_const_smul_field c _

/-- All derivatives in time are additive on smooth paths. -/
theorem iterate_timeDeriv_add {u v : PairPath M} (hu : IsSmoothPairPath u)
    (hv : IsSmoothPairPath v) (j : ℕ) :
    timeDeriv^[j] (u + v) = timeDeriv^[j] u + timeDeriv^[j] v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, timeDeriv_add (isSmoothPairPath_iterate_timeDeriv hu j)
      (isSmoothPairPath_iterate_timeDeriv hv j), ← Function.iterate_succ_apply' timeDeriv,
      ← Function.iterate_succ_apply' timeDeriv]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- All derivatives in time are homogeneous. -/
theorem iterate_timeDeriv_smul (c : ℝ) (u : PairPath M) (j : ℕ) :
    timeDeriv^[j] (c • u) = c • timeDeriv^[j] u :=
  (Function.Semiconj.iterate_right (fun v => (timeDeriv_smul c v).symm) j).eq u |>.symm

/-- The derivatives along the frame are homogeneous. -/
theorem iteratedDeriv_smul (e : OrientedFrame o) (w : List (Fin 3)) (c : ℝ) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    e.iteratedDeriv w (c • f) = c • e.iteratedDeriv w f := by
  induction w with
  | nil => rfl
  | cons i v ih =>
    change e.deriv i (e.iteratedDeriv v _) = c • e.deriv i (e.iteratedDeriv v _)
    rw [ih]
    funext x
    have hd := (e.contMDiff_iteratedDeriv v hf x).mdifferentiableAt (by simp)
    change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (c • e.iteratedDeriv v f) x (e.toFun i x) = _
    rw [const_smul_mfderiv hd c]
    rfl

/-- The path has, on the times in `S`, all derivatives bounded by multiples of `φ`. -/
def IsBoundedBy (e : OrientedFrame o) (S : Set ℝ) (φ : ℝ → ℝ) (u : PairPath M) : Prop :=
  ∀ (j : ℕ) (w : List (Fin 3)), ∃ C : ℝ, ∀ t ∈ S, ∀ x,
    ‖e.iteratedDeriv w (timeDeriv^[j] u t).1 x‖ ≤ C * φ t ∧
      ∀ a, ‖e.iteratedDeriv w ((timeDeriv^[j] u t).2 a) x‖ ≤ C * φ t

variable {e : OrientedFrame o} {S : Set ℝ} {φ ψ : ℝ → ℝ}

/-- A larger weight bounds too. -/
theorem IsBoundedBy.mono {u : PairPath M} (h : IsBoundedBy e S φ u) (hφ : ∀ t ∈ S, 0 ≤ φ t)
    (hψ : ∀ t ∈ S, φ t ≤ ψ t) : IsBoundedBy e S ψ u := fun j w => by
  obtain ⟨C, hC⟩ := h j w
  refine ⟨|C|, fun t ht x => ?_⟩
  have hle : C * φ t ≤ |C| * ψ t :=
    mul_le_mul (le_abs_self C) (hψ t ht) (hφ t ht) (abs_nonneg C)
  exact ⟨(hC t ht x).1.trans hle, fun a => ((hC t ht x).2 a).trans hle⟩

/-- The bounds add. -/
theorem IsBoundedBy.add {u v : PairPath M} (hu : IsSmoothPairPath u) (hv : IsSmoothPairPath v)
    (h : IsBoundedBy e S φ u) (h' : IsBoundedBy e S φ v) : IsBoundedBy e S φ (u + v) :=
  fun j w => by
  obtain ⟨C, hC⟩ := h j w
  obtain ⟨D, hD⟩ := h' j w
  have hju := isSmoothPairPath_iterate_timeDeriv hu j
  have hjv := isSmoothPairPath_iterate_timeDeriv hv j
  have key : ∀ {F G : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → IsSmoothFamily G → ∀ t x,
      ‖e.iteratedDeriv w (F t) x‖ ≤ C * φ t → ‖e.iteratedDeriv w (G t) x‖ ≤ D * φ t →
        ‖e.iteratedDeriv w (fun y => F t y + G t y) x‖ ≤ (C + D) * φ t := fun hF hG t x hf hg => by
    rw [iteratedDeriv_add e w (contMDiff_slice hF t) (contMDiff_slice hG t), add_mul]
    exact norm_add_le_of_le hf hg
  refine ⟨C + D, fun t ht x => ?_⟩
  rw [iterate_timeDeriv_add hu hv]
  exact ⟨key hju.1 hjv.1 t x (hC t ht x).1 (hD t ht x).1,
    fun a => key (hju.2 a) (hjv.2 a) t x ((hC t ht x).2 a) ((hD t ht x).2 a)⟩

/-- The bounds scale. -/
theorem IsBoundedBy.smul {u : PairPath M} (hu : IsSmoothPairPath u) (h : IsBoundedBy e S φ u)
    (c : ℝ) : IsBoundedBy e S φ (c • u) := fun j w => by
  obtain ⟨C, hC⟩ := h j w
  have hju := isSmoothPairPath_iterate_timeDeriv hu j
  have key : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → ∀ t x,
      ‖e.iteratedDeriv w (F t) x‖ ≤ C * φ t →
        ‖e.iteratedDeriv w (c • F t) x‖ ≤ |c| * C * φ t := fun hF t x hf => by
    rw [iteratedDeriv_smul e w c (contMDiff_slice hF t), Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg c)
  refine ⟨|c| * C, fun t ht x => ?_⟩
  rw [iterate_timeDeriv_smul]
  exact ⟨key hju.1 t x (hC t ht x).1, fun a => key (hju.2 a) t x ((hC t ht x).2 a)⟩

/-- Zero is bounded by every weight. -/
theorem isBoundedBy_zero : IsBoundedBy e S φ 0 := fun j w => by
  refine ⟨0, fun t _ x => ?_⟩
  have h : timeDeriv^[j] (0 : PairPath M) = 0 := by
    simpa using iterate_timeDeriv_smul (0 : ℝ) (0 : PairPath M) j
  have h' : e.iteratedDeriv w (0 : M → ℍ[ℝ]) = 0 := by
    simpa using iteratedDeriv_smul e w (0 : ℝ) (contMDiff_const (c := (0 : ℍ[ℝ])))
  simp [h, h']

/-- Exponential smallness is closed under sums. -/
theorem isExpSmall_add {u v : PairPath M} (hu : IsSmoothPairPath u) (hv : IsSmoothPairPath v)
    (h : IsExpSmall e S u) (h' : IsExpSmall e S v) : IsExpSmall e S (u + v) := by
  obtain ⟨δ, hδ, hb⟩ := h
  obtain ⟨δ', hδ', hb'⟩ := h'
  have hw : ∀ {r r' : ℝ}, r ≤ r' → ∀ t ∈ S,
      Real.exp (-r' * |t|) ≤ Real.exp (-r * |t|) := fun hr t _ =>
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
  exact ⟨min δ δ', lt_min hδ hδ', IsBoundedBy.add hu hv
    (IsBoundedBy.mono (φ := fun t => Real.exp (-δ * |t|)) hb (fun t _ => (Real.exp_pos _).le)
      (hw (min_le_left _ _)))
    (IsBoundedBy.mono (φ := fun t => Real.exp (-δ' * |t|)) hb' (fun t _ => (Real.exp_pos _).le)
      (hw (min_le_right _ _)))⟩

variable (e) in
/-- The decaying sections as a linear space. -/
def sectionsSubmodule : Submodule ℝ (PairPath M) where
  carrier := {u | u ∈ smoothPaths M ∧ IsExpSmall e univ u}
  zero_mem' := ⟨zero_mem _, 1, one_pos, isBoundedBy_zero⟩
  add_mem' hu hv := ⟨add_mem hu.1 hv.1, isExpSmall_add hu.1.1 hv.1.1 hu.2 hv.2⟩
  smul_mem' c _ hu := ⟨Submodule.smul_mem _ c hu.1, hu.2.choose, hu.2.choose_spec.1,
    IsBoundedBy.smul hu.1.1 hu.2.choose_spec.2 c⟩

variable (e) in
/-- The orientation sections as a linear space. -/
def orientationSubmodule : Submodule ℝ (PairPath M) where
  carrier := {u | u ∈ smoothPaths M ∧ IsExpSmall e (Ici 0) u ∧
    ∀ η > 0, IsBoundedBy e (Iic 0) (fun t => Real.exp (η * |t|)) u}
  zero_mem' := ⟨zero_mem _, ⟨1, one_pos, isBoundedBy_zero⟩, fun _ _ => isBoundedBy_zero⟩
  add_mem' hu hv := ⟨add_mem hu.1 hv.1, isExpSmall_add hu.1.1 hv.1.1 hu.2.1 hv.2.1,
    fun η hη => (hu.2.2 η hη).add hu.1.1 hv.1.1 (hv.2.2 η hη)⟩
  smul_mem' c _ hu := ⟨Submodule.smul_mem _ c hu.1,
    ⟨hu.2.1.choose, hu.2.1.choose_spec.1, IsBoundedBy.smul hu.1.1 hu.2.1.choose_spec.2 c⟩,
    fun η hη => (hu.2.2 η hη).smul hu.1.1 c⟩

/-- Its elements are the decaying sections. -/
theorem coe_sectionsSubmodule :
    (sectionsSubmodule e : Set (PairPath M)) = InstantonFloer.Closed.sections e :=
  Set.ext fun _ => ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩⟩

/-- Its elements are the orientation sections. -/
theorem coe_orientationSubmodule :
    (orientationSubmodule e : Set (PairPath M)) = orientationSections e :=
  Set.ext fun _ => ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1, h.2.2⟩,
    fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- The decaying sections are smooth. -/
theorem sectionsSubmodule_le_smoothPaths : sectionsSubmodule e ≤ smoothPaths M := fun _ h => h.1

/-- The orientation sections are smooth. -/
theorem orientationSubmodule_le_smoothPaths : orientationSubmodule e ≤ smoothPaths M :=
  fun _ h => h.1

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The evaluations at a point are linear. -/
theorem isLinearMap_evalForms (U : Submodule ℝ (PairPath M)) {q : PairPath M → ℝ}
    (hq : q ∈ evalForms M) : IsLinearMap ℝ fun u : U => q u := by
  obtain ⟨p, w, rfl⟩ := hq
  constructor
  · intro u v
    simp [inner_add_left, Finset.sum_add_distrib]
    ring
  · intro c u
    simp [inner_smul_left, ← Finset.mul_sum, mul_add]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A path that is not zero has a positive evaluation. -/
theorem exists_evalForms_pos {u : PairPath M} (hu : u ≠ 0) : ∃ q ∈ evalForms M, 0 < q u := by
  obtain ⟨t, x, h⟩ : ∃ t x, (u t).1 x ≠ 0 ∨ ∃ a, (u t).2 a x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hu (funext fun t => Prod.ext (funext fun x => (hne t x).1)
      (funext fun a => funext fun x => (hne t x).2 a))
  refine ⟨_, ⟨(t, x), ((u t).1 x, fun a => (u t).2 a x), rfl⟩, ?_⟩
  have h0 : 0 ≤ ∑ a, ⟪(u t).2 a x, (u t).2 a x⟫ :=
    Finset.sum_nonneg fun a _ => real_inner_self_nonneg
  rcases h with h | ⟨a, ha⟩
  · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 h) h0
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (Finset.sum_pos'
      (fun a _ => real_inner_self_nonneg) ⟨a, Finset.mem_univ a, real_inner_self_pos.2 ha⟩)

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The evaluations separate paths. -/
theorem eq_zero_of_evalForms {u : PairPath M} (h : ∀ q ∈ evalForms M, q u = 0) : u = 0 := by
  by_contra hu
  obtain ⟨q, hq, hpos⟩ := exists_evalForms_pos hu
  exact hpos.ne' (h q hq)

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The complex structure is additive. -/
theorem pairI_add (u v : Pair M) : pairI (u + v) = pairI u + pairI v := by
  refine Prod.ext (neg_add _ _) (funext fun a => ?_)
  fin_cases a <;> simp [pairI, add_comm]

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The complex structure is homogeneous. -/
theorem pairI_smul (c : ℝ) (u : Pair M) : pairI (c • u) = c • pairI u := by
  refine Prod.ext (smul_neg c (u.2 0)).symm (funext fun a => ?_)
  fin_cases a <;> simp [pairI]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The complex structure keeps smooth pairs. -/
theorem isSmoothPair_pairI {u : Pair M} (hu : IsSmoothPair u) : IsSmoothPair (pairI u) := by
  refine ⟨(hu.2.2 0).1.neg, fun x => by simp [pairI, (hu.2.2 0).2 x], fun a => ?_⟩
  fin_cases a
  · exact ⟨hu.1, hu.2.1⟩
  · exact hu.2.2 2
  · exact ⟨(hu.2.2 1).1.neg, fun x => by simp [pairI, (hu.2.2 1).2 x]⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e}
  {π : P.Element} {A : ℝ → Form M}

/-- **The deformed operators of a path of connections are linear on smooth paths.** -/
theorem isLinearMap_pathOperator (hA : ∀ t, IsConnection (A t)) (s : ℝ → ℝ)
    {U : Submodule ℝ (PairPath M)} (hU : U ≤ smoothPaths M) :
    IsLinearMap ℝ fun u : U => pathOperator (fun t => hessian P π (A t)) s (u : PairPath M) := by
  have hsl : ∀ (u : U) t, IsSmoothPair ((u : PairPath M) t) :=
    fun u t => isSmoothPair_slice (hU u.2) t
  constructor
  · intro u v
    funext t
    change timeDeriv ((u : PairPath M) + (v : PairPath M)) t +
      deformedOperator _ _ ((u : PairPath M) t + (v : PairPath M) t) = _
    simp only [timeDeriv_add (hU u.2).1 (hU v.2).1, deformedOperator, pairI_add,
      hessian_add P π (hA t) (isSmoothPair_pairI (hsl u t)) (isSmoothPair_pairI (hsl v t)),
      hessian_add P π (hA t) (hsl u t) (hsl v t), pairI_add]
    simp only [pathOperator, deformedOperator, Pi.add_apply, smul_add]
    abel
  · intro c u
    funext t
    change timeDeriv (c • (u : PairPath M)) t + deformedOperator _ _ (c • (u : PairPath M) t) = _
    simp only [timeDeriv_smul, deformedOperator, pairI_smul,
      hessian_smul P π (hA t) (isSmoothPair_pairI (hsl u t)), hessian_smul P π (hA t) (hsl u t),
      pairI_smul]
    simp only [pathOperator, deformedOperator, Pi.smul_apply, smul_add, smul_sub, smul_comm c]

/-- **The linearised operator is linear on smooth paths.** -/
theorem isLinearMap_linearizedOperator (hA : ∀ t, IsConnection (A t))
    {U : Submodule ℝ (PairPath M)} (hU : U ≤ smoothPaths M) :
    IsLinearMap ℝ fun u : U => linearizedOperator P π A (u : PairPath M) := by
  constructor
  · intro u v
    funext t
    change timeDeriv ((u : PairPath M) + (v : PairPath M)) t -
      hessian P π (A t) ((u : PairPath M) t + (v : PairPath M) t) = _
    rw [timeDeriv_add (hU u.2).1 (hU v.2).1, hessian_add P π (hA t)
      (isSmoothPair_slice (hU u.2) t) (isSmoothPair_slice (hU v.2) t)]
    simp only [linearizedOperator, Pi.add_apply]
    abel
  · intro c u
    funext t
    change timeDeriv (c • (u : PairPath M)) t - hessian P π (A t) (c • (u : PairPath M) t) = _
    rw [timeDeriv_smul, hessian_smul P π (hA t) (isSmoothPair_slice (hU u.2) t)]
    simp only [linearizedOperator, Pi.smul_apply, smul_sub]

end FarTopology.InstantonClosed.Cylinder
