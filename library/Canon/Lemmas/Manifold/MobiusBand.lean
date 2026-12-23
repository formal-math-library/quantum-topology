/-
The Möbius band as a smooth twisted bundle of intervals over the circle.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Möbius band over the circle

Mathlib-only material used by the tests of smooth `I`-bundles: a twisted bundle.

* A fibre bundle given by coordinate changes (`FiberBundleCore`), over a charted base and with a
  charted fibre, is charted by its local trivialisations followed by the product charts.  If the
  coordinate changes are smooth, then the total space is a manifold and the local
  trivialisations and their inverses are smooth.
* `Manifold.mobiusCore`: the Möbius band, with fibre `[0, 1]` over the circle, given by two
  trivialisations which agree over the upper half circle and differ by `t ↦ 1 - t` over the
  lower half circle.  `Manifold.MobiusBand` is its total space, a smooth manifold with boundary,
  and `Manifold.MobiusBand.core` its core circle.
* `Manifold.MobiusBand.exists_eq_of_sections`: any two continuous sections of the Möbius band
  meet.  Hence the Möbius band is twisted, that is, no trivialisation is defined over the whole
  circle (`Manifold.MobiusBand.not_exists_trivialization_univ`), and the same holds for its
  product with any non-empty space.
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace FiberBundleCore

variable {ι B F HB HF : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace HB]
  [TopologicalSpace HF] [ChartedSpace HB B] [ChartedSpace HF F] (Z : FiberBundleCore ι B F)

/-- The total space of a fibre bundle given by coordinate changes, over a charted base and with
a charted fibre, is charted by its local trivialisations followed by the product charts. -/
@[reducible] def totalSpaceChartedSpace : ChartedSpace (ModelProd HB HF) Z.TotalSpace where
  atlas := {c | ∃ i, ∃ c' ∈ atlas (ModelProd HB HF) (B × F),
    c = (Z.localTriv i).toOpenPartialHomeomorph ≫ₕ c'}
  chartAt x := (Z.localTrivAt x.proj).toOpenPartialHomeomorph ≫ₕ
    chartAt (ModelProd HB HF) (Z.localTrivAt x.proj x)
  mem_chart_source x :=
    ⟨Z.mk_mem_localTrivAt_source x.proj x.2,
      mem_chart_source (ModelProd HB HF) (Z.localTrivAt x.proj x)⟩
  chart_mem_atlas _ := ⟨_, _, chart_mem_atlas _ _, rfl⟩

attribute [local instance] totalSpaceChartedSpace

variable {𝕜 EB EF : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup EB]
  [NormedSpace 𝕜 EB] [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] (IB : ModelWithCorners 𝕜 EB HB)
  (IF : ModelWithCorners 𝕜 EF HF) {n : WithTop ℕ∞}

/-- Two local trivialisations of a fibre bundle core differ by a coordinate change. -/
theorem localTriv_localTriv_symm (i j : ι) {q : B × F} (hq : q ∈ (Z.trivChange i j).source) :
    Z.localTriv j ((Z.localTriv i).toOpenPartialHomeomorph.symm q) = Z.trivChange i j q := by
  obtain ⟨hi, hj⟩ := (Z.mem_trivChange_source i j q).1 hq
  change (q.1, Z.coordChange (Z.indexAt q.1) j q.1 (Z.coordChange i (Z.indexAt q.1) q.1 q.2)) =
    (q.1, Z.coordChange i j q.1 q.2)
  rw [Z.coordChange_comp i (Z.indexAt q.1) j q.1 ⟨⟨hi, Z.mem_baseSet_at q.1⟩, hj⟩]

/-- If the coordinate changes of a fibre bundle core are smooth, then the composite of the
inverse of one local trivialisation and another is smooth where it is defined. -/
theorem contMDiffAt_localTriv_comp_symm
    (h : ∀ i j, ContMDiffOn (IB.prod IF) (IB.prod IF) n (Z.trivChange i j)
      (Z.trivChange i j).source) (i j : ι) {q : B × F} (hq : q ∈ (Z.trivChange i j).source) :
    ContMDiffAt (IB.prod IF) (IB.prod IF) n
      (Z.localTriv j ∘ (Z.localTriv i).toOpenPartialHomeomorph.symm) q := by
  have hT := (h i j q hq).contMDiffAt ((Z.trivChange i j).open_source.mem_nhds hq)
  refine hT.congr_of_eventuallyEq ?_
  filter_upwards [(Z.trivChange i j).open_source.mem_nhds hq] with q' hq'
  exact Z.localTriv_localTriv_symm i j hq'

/-- If the coordinate changes of a fibre bundle core are smooth, then so are its local
trivialisations, for the charts `totalSpaceChartedSpace` on the total space. -/
theorem contMDiffOn_localTriv
    (h : ∀ i j, ContMDiffOn (IB.prod IF) (IB.prod IF) n (Z.trivChange i j)
      (Z.trivChange i j).source) (i : ι) :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n (Z.localTriv i) (Z.localTriv i).source := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨(Z.localTriv i).toOpenPartialHomeomorph.continuousAt hx, ?_⟩
  have hx' : x ∈ (Z.localTriv (Z.indexAt x.proj)).source :=
    Z.mk_mem_localTrivAt_source x.proj x.2
  have hq : Z.localTriv (Z.indexAt x.proj) x ∈ (Z.trivChange (Z.indexAt x.proj) i).source := by
    rw [Z.mem_trivChange_source]
    exact ⟨Z.mem_baseSet_at _, hx⟩
  have key := (contMDiffAt_iff.1 (Z.contMDiffAt_localTriv_comp_symm IB IF h _ i hq)).2
  have e1 : (Z.localTriv i ∘ (Z.localTriv (Z.indexAt x.proj)).toOpenPartialHomeomorph.symm)
      (Z.localTriv (Z.indexAt x.proj) x) = Z.localTriv i x :=
    congrArg (Z.localTriv i) ((Z.localTriv (Z.indexAt x.proj)).toOpenPartialHomeomorph.left_inv hx')
  rw [e1] at key
  exact key

/-- If the coordinate changes of a fibre bundle core are smooth, then so are the inverses of
its local trivialisations, for the charts `totalSpaceChartedSpace` on the total space. -/
theorem contMDiffOn_localTriv_symm
    (h : ∀ i j, ContMDiffOn (IB.prod IF) (IB.prod IF) n (Z.trivChange i j)
      (Z.trivChange i j).source) (i : ι) :
    ContMDiffOn (IB.prod IF) (IB.prod IF) n (Z.localTriv i).toOpenPartialHomeomorph.symm
      (Z.localTriv i).target := by
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨(Z.localTriv i).toOpenPartialHomeomorph.symm.continuousAt hq, ?_⟩
  have hq' : q ∈ (Z.trivChange i (Z.indexAt q.1)).source := by
    rw [Z.mem_trivChange_source]
    exact ⟨(Z.mem_localTriv_target i q).1 hq, Z.mem_baseSet_at _⟩
  have key := (contMDiffAt_iff.1 (Z.contMDiffAt_localTriv_comp_symm IB IF h i _ hq')).2
  exact key

/-- If the coordinate changes of a fibre bundle core over a manifold, with fibre a manifold, are
smooth, then its total space with the charts `totalSpaceChartedSpace` is a manifold. -/
theorem isManifold_totalSpace [IsManifold (IB.prod IF) n (B × F)]
    (h : ∀ i j, ContMDiffOn (IB.prod IF) (IB.prod IF) n (Z.trivChange i j)
      (Z.trivChange i j).source) :
    IsManifold (IB.prod IF) n Z.TotalSpace := by
  refine isManifold_of_contDiffOn (IB.prod IF) n Z.TotalSpace ?_
  rintro _ _ ⟨i, c, hc, rfl⟩ ⟨j, c', hc', rfl⟩
  rintro _ ⟨hu, u, rfl⟩
  rw [mem_preimage, (IB.prod IF).left_inv] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  have hq : c.symm u ∈ (Z.trivChange i j).source := by
    rw [Z.mem_trivChange_source]
    exact ⟨(Z.mem_localTriv_target i _).1 hu2, hu3⟩
  have key := ((contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
    (IsManifold.subset_maximalAtlas hc') (c.map_target hu1) hu4).1
    (Z.contMDiffAt_localTriv_comp_symm IB IF h i j hq)).2
  rw [c.extend_coe, Function.comp_apply, c.right_inv hu1] at key
  exact key.mono inter_subset_right

/-- The fibre coordinates of a point in two local trivialisations of a fibre bundle core differ
by the coordinate change. -/
theorem localTriv_snd_eq (i j : ι) {x : Z.TotalSpace} (hi : x.proj ∈ Z.baseSet i)
    (hj : x.proj ∈ Z.baseSet j) :
    (Z.localTriv j x).2 = Z.coordChange i j x.proj (Z.localTriv i x).2 :=
  (Z.coordChange_comp (Z.indexAt x.proj) i j x.proj ⟨⟨Z.mem_baseSet_at _, hi⟩, hj⟩ x.2).symm

end FiberBundleCore

namespace unitInterval

/-- The reflection `t ↦ 1 - t` of the unit interval is smooth. -/
theorem contMDiff_symm : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨continuous_symm, ?_⟩
  have hv : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : unitInterval => (t : ℝ)) :=
    contMDiff_subtypeVal_Icc
  exact contMDiff_const.sub hv

end unitInterval

namespace Manifold

/-- A point of the circle other than `1` and `-1` has non-zero imaginary part. -/
theorem _root_.Circle.im_ne_zero_of_ne {z : Circle} (h1 : (z : ℂ) ≠ 1) (h2 : (z : ℂ) ≠ -1) :
    (z : ℂ).im ≠ 0 := by
  intro h
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hr | hr
  · exact h1 (Complex.ext (by simp [hr]) (by simp [h]))
  · exact h2 (Complex.ext (by simp [hr]) (by simp [h]))

/-- The coordinate change of the Möbius band between the trivialisations `i` and `j` over the
point `z` of the circle: the identity of the interval if `i = j` or `z` lies in the upper half
plane, the reflection `t ↦ 1 - t` otherwise. -/
def mobiusChange (i j : Bool) (z : Circle) (t : unitInterval) : unitInterval :=
  if i = j ∨ 0 < (z : ℂ).im then t else unitInterval.symm t

/-- The coordinate changes of the Möbius band are smooth maps of the annulus `S¹ × [0, 1]`
where they are used: for `i = j`, and off the real axis. -/
theorem contMDiffOn_mobiusChange (i j : Bool) :
    ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : Circle × unitInterval => (p.1, mobiusChange i j p.1 p.2))
      {p | i = j ∨ (p.1 : ℂ).im ≠ 0} := by
  by_cases hij : i = j
  · refine contMDiffOn_id.congr ?_
    intro p _
    simp [mobiusChange, hij]
  have hc : Continuous fun p : Circle × unitInterval => (p.1 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hA : IsOpen {p : Circle × unitInterval | 0 < (p.1 : ℂ).im} :=
    isOpen_lt continuous_const hc
  have hB : IsOpen {p : Circle × unitInterval | (p.1 : ℂ).im < 0} :=
    isOpen_lt hc continuous_const
  have h1 : ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : Circle × unitInterval => (p.1, mobiusChange i j p.1 p.2))
      {p | 0 < (p.1 : ℂ).im} := by
    refine contMDiffOn_id.congr ?_
    intro p hp
    have hp' : 0 < (p.1 : ℂ).im := hp
    simp [mobiusChange, hp']
  have h2 : ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : Circle × unitInterval => (p.1, mobiusChange i j p.1 p.2))
      {p | (p.1 : ℂ).im < 0} := by
    have h3 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
        (Prod.map (id : Circle → Circle) unitInterval.symm) :=
      contMDiff_id.prodMap unitInterval.contMDiff_symm
    refine h3.contMDiffOn.congr ?_
    intro p hp
    have hp' : ¬ 0 < (p.1 : ℂ).im := not_lt.2 (le_of_lt hp)
    simp [mobiusChange, hij, hp', Prod.map]
  refine (h1.union_of_isOpen h2 hA hB).mono ?_
  rintro p (h | h)
  · exact absurd h hij
  · rcases lt_or_gt_of_ne h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

/-- The Möbius band over the circle, given by coordinate changes: two trivialisations, over the
circle without `-1` and over the circle without `1`, which agree over the upper half circle and
differ by the reflection of the interval over the lower half circle. -/
def mobiusCore : FiberBundleCore Bool Circle unitInterval where
  baseSet i := {z | (z : ℂ) ≠ bif i then 1 else -1}
  isOpen_baseSet i := isOpen_ne_fun continuous_subtype_val continuous_const
  indexAt z := decide ((z : ℂ) = -1)
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = -1
    · simp [h]
      norm_num
    · simp [h]
  coordChange := mobiusChange
  coordChange_self i z _ t := by simp [mobiusChange]
  continuousOn_coordChange i j := by
    refine (continuous_snd.comp_continuousOn (contMDiffOn_mobiusChange i j).continuousOn).mono ?_
    rintro p ⟨⟨hi, hj⟩, -⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr ?_
      cases i <;> cases j
      · exact absurd rfl hij
      · exact Circle.im_ne_zero_of_ne hj hi
      · exact Circle.im_ne_zero_of_ne hi hj
      · exact absurd rfl hij
  coordChange_comp i j k z _ t := by
    by_cases h : 0 < (z : ℂ).im
    · simp [mobiusChange, h]
    · cases i <;> cases j <;> cases k <;> simp [mobiusChange, h]

/-- The Möbius band: the total space of the twisted bundle with fibre `[0, 1]` over the
circle. -/
abbrev MobiusBand : Type := mobiusCore.TotalSpace

/-- The Möbius band is charted by its two trivialisations followed by the charts of the annulus
`S¹ × [0, 1]`. -/
instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
    MobiusBand :=
  mobiusCore.totalSpaceChartedSpace

/-- The core circle of the Möbius band: the middle point of every fibre. -/
def MobiusBand.core (z : Circle) : MobiusBand := ⟨z, ⟨1 / 2, by norm_num, by norm_num⟩⟩

/-- The trivialisation changes of the Möbius band are smooth. -/
theorem MobiusBand.contMDiffOn_trivChange (i j : Bool) :
    ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (mobiusCore.trivChange i j) (mobiusCore.trivChange i j).source := by
  refine (contMDiffOn_mobiusChange i j).mono ?_
  rintro p ⟨⟨hi, hj⟩, -⟩
  by_cases hij : i = j
  · exact Or.inl hij
  · refine Or.inr ?_
    cases i <;> cases j
    · exact absurd rfl hij
    · exact Circle.im_ne_zero_of_ne hj hi
    · exact Circle.im_ne_zero_of_ne hi hj
    · exact absurd rfl hij

/-- The Möbius band is a smooth manifold with boundary. -/
instance : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ MobiusBand :=
  mobiusCore.isManifold_totalSpace (𝓡 1) (𝓡∂ 1) MobiusBand.contMDiffOn_trivChange

/-- The two trivialisations of the Möbius band are smooth. -/
theorem MobiusBand.contMDiffOn_localTriv (i : Bool) :
    ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (mobiusCore.localTriv i)
      (mobiusCore.localTriv i).source :=
  mobiusCore.contMDiffOn_localTriv (𝓡 1) (𝓡∂ 1) MobiusBand.contMDiffOn_trivChange i

/-- The inverses of the two trivialisations of the Möbius band are smooth. -/
theorem MobiusBand.contMDiffOn_localTriv_symm (i : Bool) :
    ContMDiffOn ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (mobiusCore.localTriv i).toOpenPartialHomeomorph.symm (mobiusCore.localTriv i).target :=
  mobiusCore.contMDiffOn_localTriv_symm (𝓡 1) (𝓡∂ 1) MobiusBand.contMDiffOn_trivChange i

/-- In both trivialisations of the Möbius band the core circle is the level `1/2`. -/
theorem MobiusBand.localTriv_core (i : Bool) (z : Circle) :
    ((mobiusCore.localTriv i (MobiusBand.core z)).2 : ℝ) = 1 / 2 := by
  change ((mobiusChange (mobiusCore.indexAt z) i z ⟨1 / 2, _⟩ : unitInterval) : ℝ) = 1 / 2
  unfold mobiusChange
  split_ifs
  · rfl
  · rw [unitInterval.coe_symm_eq]
    norm_num

/-- A continuous real function on a closed interval which does not vanish has the same sign at
both ends. -/
theorem _root_.ContinuousOn.mul_pos_of_forall_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, f x ≠ 0) : 0 < f a * f b := by
  have ha := h0 a (left_mem_Icc.2 hab)
  have hb := h0 b (right_mem_Icc.2 hab)
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · exact mul_pos_of_neg_of_neg ha' hb'
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf ⟨ha'.le, hb'.le⟩
    exact absurd hfx (h0 x hx)
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf ⟨hb'.le, ha'.le⟩
    exact absurd hfx (h0 x hx)
  · exact mul_pos ha' hb'

/-- Any two continuous sections of the Möbius band over the circle meet. -/
theorem MobiusBand.exists_eq_of_sections {a b : Circle → MobiusBand} (ha : Continuous a)
    (hb : Continuous b) (hpa : ∀ z, mobiusCore.proj (a z) = z)
    (hpb : ∀ z, mobiusCore.proj (b z) = z) : ∃ z, a z = b z := by
  by_contra hab'
  have hab : ∀ z, a z ≠ b z := fun z h => hab' ⟨z, h⟩
  -- the difference of the fibre coordinates of the two sections in the trivialisation `i`,
  -- along `θ ↦ exp (i θ)`
  set d : Bool → ℝ → ℝ := fun i θ =>
    ((mobiusCore.localTriv i (a (Circle.exp θ))).2 : ℝ) -
      ((mobiusCore.localTriv i (b (Circle.exp θ))).2 : ℝ) with hd
  have hsrc : ∀ (f : Circle → MobiusBand), (∀ z, mobiusCore.proj (f z) = z) → ∀ i z,
      z ∈ mobiusCore.baseSet i → f z ∈ (mobiusCore.localTriv i).source := fun f hf i z h => by
    rw [(mobiusCore.localTriv i).mem_source, hf z]
    exact h
  have hdc : ∀ i (s : Set ℝ), (∀ θ ∈ s, Circle.exp θ ∈ mobiusCore.baseSet i) →
      ContinuousOn (d i) s := by
    intro i s hs
    have h : ∀ f : Circle → MobiusBand, Continuous f → (∀ z, mobiusCore.proj (f z) = z) →
        ContinuousOn (fun θ => mobiusCore.localTriv i (f (Circle.exp θ))) s := fun f hf hpf =>
      (mobiusCore.localTriv i).continuousOn.comp (hf.comp Circle.exp.continuous).continuousOn
        fun θ hθ => hsrc f hpf i _ (hs θ hθ)
    exact ((continuous_subtype_val.comp continuous_snd).comp_continuousOn (h a ha hpa)).sub
      ((continuous_subtype_val.comp continuous_snd).comp_continuousOn (h b hb hpb))
  have hd0 : ∀ i θ, Circle.exp θ ∈ mobiusCore.baseSet i → d i θ ≠ 0 := by
    intro i θ hθ h
    have h2 : mobiusCore.localTriv i (a (Circle.exp θ)) =
        mobiusCore.localTriv i (b (Circle.exp θ)) := by
      refine Prod.ext ?_ (Subtype.ext (sub_eq_zero.1 h))
      rw [(mobiusCore.localTriv i).coe_fst (hsrc a hpa i _ hθ),
        (mobiusCore.localTriv i).coe_fst (hsrc b hpb i _ hθ)]
      exact (hpa _).trans (hpb _).symm
    exact hab _ ((mobiusCore.localTriv i).injOn (hsrc a hpa i _ hθ) (hsrc b hpb i _ hθ) h2)
  have hre : ∀ θ : ℝ, (Circle.exp θ : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_re θ
  have him : ∀ θ : ℝ, (Circle.exp θ : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_im θ
  have hb0 : ∀ θ : ℝ, 0 ≤ Real.cos θ → Circle.exp θ ∈ mobiusCore.baseSet false := by
    intro θ hθ h
    have h' : (Circle.exp θ : ℂ).re = (-1 : ℂ).re := congrArg Complex.re h
    rw [hre] at h'
    norm_num at h'
    linarith
  have hb1 : ∀ θ : ℝ, Real.cos θ ≤ 0 → Circle.exp θ ∈ mobiusCore.baseSet true := by
    intro θ hθ h
    have h' : (Circle.exp θ : ℂ).re = (1 : ℂ).re := congrArg Complex.re h
    rw [hre] at h'
    norm_num at h'
    linarith
  -- over the upper half circle the two trivialisations agree, over the lower they differ by `σ`
  have hchange : ∀ f : Circle → MobiusBand, (∀ z, mobiusCore.proj (f z) = z) → ∀ θ,
      Real.cos θ = 0 → (mobiusCore.localTriv true (f (Circle.exp θ))).2 =
        mobiusChange false true (Circle.exp θ)
          (mobiusCore.localTriv false (f (Circle.exp θ))).2 := by
    intro f hf θ hθ
    have hp : (f (Circle.exp θ)).proj = Circle.exp θ := hf _
    have h := mobiusCore.localTriv_snd_eq false true (x := f (Circle.exp θ))
      (hp.symm ▸ hb0 θ hθ.ge) (hp.symm ▸ hb1 θ hθ.le)
    rw [hp] at h
    exact h
  have hup : d true (Real.pi / 2) = d false (Real.pi / 2) := by
    have hs : 0 < (Circle.exp (Real.pi / 2) : ℂ).im := by
      rw [him, Real.sin_pi_div_two]
      exact one_pos
    simp only [hd]
    rw [hchange a hpa _ Real.cos_pi_div_two, hchange b hpb _ Real.cos_pi_div_two]
    simp only [mobiusChange, hs, or_true, if_true]
  have hdown : d true (-(Real.pi / 2)) = -d false (-(Real.pi / 2)) := by
    have hs : ¬ 0 < (Circle.exp (-(Real.pi / 2)) : ℂ).im := by
      rw [him, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
    have hc : Real.cos (-(Real.pi / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
    simp only [hd]
    rw [hchange a hpa _ hc, hchange b hpb _ hc]
    simp only [mobiusChange, hs, or_false, Bool.false_eq_true, if_false, unitInterval.coe_symm_eq]
    ring
  have hper : d true (-(Real.pi / 2) + 2 * Real.pi) = d true (-(Real.pi / 2)) := by
    simp only [hd, Circle.exp_add_two_pi]
  have hpi := Real.pi_pos
  have h1 : 0 < d false (-(Real.pi / 2)) * d false (Real.pi / 2) :=
    ContinuousOn.mul_pos_of_forall_ne_zero (by linarith)
      (hdc false _ fun θ hθ => hb0 θ (Real.cos_nonneg_of_mem_Icc hθ))
      fun θ hθ => hd0 false θ (hb0 θ (Real.cos_nonneg_of_mem_Icc hθ))
  have hcos : ∀ θ ∈ Icc (Real.pi / 2) (-(Real.pi / 2) + 2 * Real.pi), Real.cos θ ≤ 0 :=
    fun θ hθ => Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
  have h2 : 0 < d true (Real.pi / 2) * d true (-(Real.pi / 2) + 2 * Real.pi) :=
    ContinuousOn.mul_pos_of_forall_ne_zero (by linarith)
      (hdc true _ fun θ hθ => hb1 θ (hcos θ hθ))
      fun θ hθ => hd0 true θ (hb1 θ (hcos θ hθ))
  rw [hper, hup, hdown] at h2
  nlinarith

/-- The Möbius band is twisted: no trivialisation of it, not even a merely continuous one, is
defined over the whole circle.  Its two boundary sections would not meet. -/
theorem MobiusBand.not_exists_trivialization_univ :
    ¬ ∃ e : Trivialization unitInterval mobiusCore.proj, e.baseSet = univ := by
  rintro ⟨e, he⟩
  have htarget : e.target = univ := by rw [e.target_eq, he, univ_prod_univ]
  have hmem : ∀ q : Circle × unitInterval, q ∈ e.target := fun q => htarget ▸ mem_univ q
  have hsymm : Continuous e.toOpenPartialHomeomorph.symm := by
    have h := e.toOpenPartialHomeomorph.continuousOn_symm
    rw [show e.toOpenPartialHomeomorph.target = univ from htarget] at h
    exact continuousOn_univ.1 h
  obtain ⟨z, hz⟩ := MobiusBand.exists_eq_of_sections
    (a := fun z => e.toOpenPartialHomeomorph.symm (z, 0))
    (b := fun z => e.toOpenPartialHomeomorph.symm (z, 1))
    (hsymm.comp (continuous_id.prodMk continuous_const))
    (hsymm.comp (continuous_id.prodMk continuous_const))
    (fun z => e.proj_symm_apply (hmem _)) (fun z => e.proj_symm_apply (hmem _))
  have h4 := congrArg e hz
  simp only [e.apply_symm_apply (hmem _)] at h4
  exact zero_ne_one (α := unitInterval) (congrArg Prod.snd h4)

/-- The product of the Möbius band with a non-empty space `N` is a twisted bundle over the
product of the circle with `N`: no trivialisation of it is defined over the whole base.  Over a
circle `S¹ × {n}` its two boundary sections would not meet. -/
theorem MobiusBand.not_exists_trivialization_prod_univ (N : Type*) [TopologicalSpace N]
    [Nonempty N] :
    ¬ ∃ e : Trivialization unitInterval (Prod.map mobiusCore.proj (id : N → N)),
      e.baseSet = univ := by
  rintro ⟨e, he⟩
  obtain ⟨n⟩ := ‹Nonempty N›
  have htarget : e.target = univ := by rw [e.target_eq, he, univ_prod_univ]
  have hmem : ∀ q : (Circle × N) × unitInterval, q ∈ e.target := fun q => htarget ▸ mem_univ q
  have hsymm : Continuous e.toOpenPartialHomeomorph.symm := by
    have h := e.toOpenPartialHomeomorph.continuousOn_symm
    rw [show e.toOpenPartialHomeomorph.target = univ from htarget] at h
    exact continuousOn_univ.1 h
  have hproj : ∀ (z : Circle) (t : unitInterval), Prod.map mobiusCore.proj (id : N → N)
      (e.toOpenPartialHomeomorph.symm ((z, n), t)) = (z, n) :=
    fun z t => e.proj_symm_apply (hmem _)
  have hc : ∀ t : unitInterval, Continuous fun z : Circle =>
      (e.toOpenPartialHomeomorph.symm ((z, n), t)).1 := fun t =>
    continuous_fst.comp
      (hsymm.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
  obtain ⟨z, hz⟩ := MobiusBand.exists_eq_of_sections (hc 0) (hc 1)
    (fun z => congrArg Prod.fst (hproj z 0)) (fun z => congrArg Prod.fst (hproj z 1))
  have h3 : e.toOpenPartialHomeomorph.symm ((z, n), 0) =
      e.toOpenPartialHomeomorph.symm ((z, n), 1) :=
    Prod.ext hz ((congrArg Prod.snd (hproj z 0)).trans (congrArg Prod.snd (hproj z 1)).symm)
  have h4 := congrArg e h3
  simp only [e.apply_symm_apply (hmem _)] at h4
  exact zero_ne_one (α := unitInterval) (congrArg Prod.snd h4)

end Manifold
