import Canon.MicrolocalSheaf.MicroSupport
import Canon.Lemmas.MicrolocalSheaf.LineSheaves
import Canon.Lemmas.MicrolocalSheaf.LineTestFunctions
import Canon.Lemmas.MicrolocalSheaf.SplitObject
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Tests for the micro-support and local boundedness

The micro-support is computed for the constant sheaves on the line, on a point of it and on a
closed half-line, the last of which fixes the sign convention.
-/

namespace MicrolocalSheaf.Sanity

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Set Filter
open scoped Manifold ContDiff Topology

universe w w' u

section General

variable {k : Type u} [Ring k] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]

/-- The micro-support of the zero object is empty. -/
theorem microSupport_isZero
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))} (hF : IsZero F) :
    microSupport I F = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨x, φ, O, hφ, hx, -, -, hns⟩ := hp univ univ_mem
  exact hns fun i V hV s => ⟨V, le_rfl, hV,
    ((shiftFunctor _ i).map_isZero hF).eq_of_tgt _ _⟩

/-- Isomorphic objects have the same micro-support. -/
theorem microSupport_congr
    {F G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))} (e : F ≅ G) :
    microSupport I F = microSupport I G := by
  refine Subset.antisymm (fun p hp U hU => ?_) (fun p hp U hU => ?_)
  all_goals
    obtain ⟨x, φ, O, hφ, hx, h0, hpU, hns⟩ := hp U hU
    refine ⟨x, φ, O, hφ, hx, h0, hpU, fun hv => hns (hv.of_iso ?_)⟩
  exacts [e.symm, e]

/-- The micro-support does not change under shifts: it sees every degree. -/
theorem microSupport_shift (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M)))
    (n : ℤ) : microSupport I (F⟦n⟧) = microSupport I F := by
  refine Subset.antisymm (fun p hp U hU => ?_) (fun p hp U hU => ?_)
  all_goals
    obtain ⟨x, φ, O, hφ, hx, h0, hpU, hns⟩ := hp U hU
    exact ⟨x, φ, O, hφ, hx, h0, hpU, by simpa only [supportStalkVanishes_shift_iff] using hns⟩

/-- The micro-support is closed. -/
theorem isClosed_microSupport
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))) :
    IsClosed (microSupport I F) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  simp only [microSupport, mem_compl_iff, mem_ofPred_eq, not_forall] at hp
  obtain ⟨U, hU, hU'⟩ := hp
  obtain ⟨U', hsub, hopen, hpU'⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (hopen.mem_nhds hpU') fun q hq hqSS => hU' ?_
  exact hqSS U (mem_of_superset (hopen.mem_nhds hq) hsub)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Scaling of covectors by a fixed number is continuous. -/
theorem continuous_smul_covector (r : ℝ) :
    Continuous fun p : Manifold.CotangentBundle I M =>
      (⟨p.proj, r • p.2⟩ : Manifold.CotangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun p => (continuousAt_hom_bundle _ _).2
    ⟨(FiberBundle.continuous_proj _ _).continuousAt, ?_⟩
  have h := ((continuousAt_hom_bundle (RingHom.id ℝ)
    (fun q : Manifold.CotangentBundle I M => q) (x₀ := p)).1 continuousAt_id).2
  refine (h.const_smul r).congr (Eventually.of_forall fun q => ?_)
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- The micro-support is a cone: it is stable under scaling of covectors by positive numbers. -/
theorem smul_mem_microSupport
    {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))}
    {p : Manifold.CotangentBundle I M} (hp : p ∈ microSupport I F) {r : ℝ} (hr : 0 < r) :
    (⟨p.proj, r • p.2⟩ : Manifold.CotangentBundle I M) ∈ microSupport I F := by
  intro U hU
  obtain ⟨x, φ, O, hφ, hxO, h0, hpU, hns⟩ :=
    hp _ ((continuous_smul_covector I r).continuousAt.preimage_mem_nhds hU)
  have hφr : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (r • φ) O := ContMDiffOn.smul (I := 𝓘(ℝ, ℝ)) contMDiffOn_const hφ
  refine ⟨x, r • φ, O, hφr, hxO, by simp [h0], ?_, ?_⟩
  · have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x :=
      (hφ.contMDiffAt (O.2.mem_nhds hxO)).mdifferentiableAt one_ne_zero
    rw [const_smul_mfderiv hd]
    exact hpU
  · convert hns using 3
    ext y
    simp [mul_neg_iff, hr, hr.not_gt]


end General

section Line

variable {k : Type} [Ring k] [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))]

/-- The micro-support of `k_Z` for a subset `Z` of the line. -/
abbrev lineSupport (k : Type) [Ring k]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))] (Z : Set ℝ) :
    Set (Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  microSupport 𝓘(ℝ, ℝ) ((DerivedCategory.singleFunctor _ 0).obj (lineSheaf k Z))

theorem mem_lineSupport [Nontrivial k] {Z : Set ℝ} (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hp : p.proj ∈ Z) (h : ∀ z ∈ Z, 0 ≤ coord p * (z - p.proj)) : p ∈ lineSupport k Z := by
  intro U hU
  let φ : ℝ → ℝ := fun y => coord p * (y - p.proj)
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 φ ((⊤ : Opens (TopCat.of ℝ)) : Set ℝ) :=
    contMDiffOn_iff_contDiffOn.2
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
  have hd : HasDerivAt φ (coord p) p.proj := by
    simpa [φ] using ((hasDerivAt_id p.proj).sub_const p.proj).const_mul (coord p)
  refine ⟨p.proj, φ, ⊤, hC, trivial, by simp [φ], ?_, ?_⟩
  · have : (⟨p.proj, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ p.proj⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ) = p := by
      obtain ⟨x, ξ⟩ := p
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      refine ContinuousLinearMap.ext_ring ?_
      exact ((coord_mk_mfderiv φ x).trans hd.deriv :)
    rw [this]
    exact mem_of_mem_nhds hU
  · exact not_supportStalkVanishes_lineSheaf hp fun z hz hzΩ => (h z hz).not_gt hzΩ.2

theorem notMem_lineSupport {Z : Set ℝ} (hZ : Z.OrdConnected)
    (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ) (hc : coord p ≠ 0) {S : Set ℝ} (hS : IsOpen S)
    (hpS : p.proj ∈ S)
    (h : ∀ x ∈ S, ∀ δ > 0, (∃ δ' > 0, δ' ≤ δ ∧ ∀ z ∈ Z, δ' ≤ |z - x|) ∨
      ∃ z ∈ Z, |z - x| < δ ∧ coord p * (z - x) < 0) :
    p ∉ lineSupport k Z := by
  intro hp
  have hU : {q : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ | q.proj ∈ S ∧ 0 < coord p * coord q} ∈
      𝓝 p :=
    ((hS.preimage continuous_covector_proj).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_coord))).mem_nhds
        ⟨hpS, mul_self_pos.2 hc⟩
  obtain ⟨x, φ, O, hφ, hxO, h0, ⟨hxS, hsign⟩, hns⟩ := hp _ hU
  rw [coord_mk_mfderiv] at hsign
  obtain ⟨δ₀, hδ₀, hball, hiff⟩ :=
    exists_ball_sign O.2 hφ hxO h0 (fun e => by rw [e, mul_zero] at hsign; exact lt_irrefl _ hsign)
  refine hns (supportStalkVanishes_of_intervals (isIntervalFlasque_lineSheaf hZ) fun V hV => ?_)
  obtain ⟨δ₁, hδ₁, hV'⟩ := Metric.isOpen_iff.1 V.2 x hV
  have hor : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ ((∀ z ∈ Z, δ ≤ |z - x|) ∨
      ∃ z ∈ Z, |z - x| < δ ∧ coord p * (z - x) < 0) := by
    rcases h x hxS (min δ₀ δ₁) (lt_min hδ₀ hδ₁) with ⟨δ, hδ, hle, hm⟩ | hm
    · exact ⟨δ, hδ, hle.trans (min_le_left _ _), hle.trans (min_le_right _ _), .inl hm⟩
    · exact ⟨_, lt_min hδ₀ hδ₁, min_le_left _ _, min_le_right _ _, .inr hm⟩
  obtain ⟨δ, hδ, hle₀, hle₁, hm⟩ := hor
  let W : Opens (TopCat.of ℝ) := ⟨Metric.ball x δ, Metric.isOpen_ball⟩
  have hW : (W : Set ℝ).OrdConnected := (convex_ball x δ).ordConnected
  have hmem : ∀ y, y ∈ (W ⊓ ⟨(O : Set ℝ) ∩ φ ⁻¹' Iio 0,
      hφ.continuousOn.isOpen_inter_preimage O.2 isOpen_Iio⟩ : Opens (TopCat.of ℝ)) ↔
      y ∈ Metric.ball x δ ∧ deriv φ x * (y - x) < 0 := fun y =>
    ⟨fun hy => ⟨hy.1, (hiff y (Metric.ball_subset_ball hle₀ hy.1)).1 hy.2.2⟩,
      fun hy => ⟨hy.1, hball (Metric.ball_subset_ball hle₀ hy.1),
        (hiff y (Metric.ball_subset_ball hle₀ hy.1)).2 hy.2⟩⟩
  refine ⟨W, (Metric.ball_subset_ball hle₁).trans hV', Metric.mem_ball_self hδ, hW, ?_,
    injective_map_lineSheaf hZ _ hW ?_⟩
  · rw [show (_ : Set ℝ) = Metric.ball x δ ∩ {y | deriv φ x * (y - x) < 0} from Set.ext hmem]
    refine hW.inter ⟨fun a ha b hb y hy => ?_⟩
    simp only [mem_ofPred_eq] at ha hb ⊢
    rcases le_or_gt 0 (deriv φ x) with hd | hd
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hd) hb
    · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left (by linarith [hy.1]) hd.le) ha
  · rcases hm with hm | ⟨z, hz, hzδ, hzc⟩
    · exact .inr fun z hz hzW => (hm z hz).not_gt (by
        have := Metric.mem_ball.1 hzW; rwa [Real.dist_eq] at this)
    · refine .inl ⟨z, hz, (hmem z).2 ⟨by rwa [Metric.mem_ball, Real.dist_eq], ?_⟩⟩
      rcases lt_or_gt_of_ne hc with hn | hp'
      · have hd : deriv φ x < 0 := (neg_iff_neg_of_mul_pos hsign).1 hn
        exact mul_neg_of_neg_of_pos hd ((neg_iff_pos_of_mul_neg hzc).1 hn)
      · have := (pos_iff_neg_of_mul_neg hzc).1 hp'
        have hd : 0 < deriv φ x := (pos_iff_pos_of_mul_pos hsign).1 hp'
        exact mul_neg_of_pos_of_neg hd this

/-- The micro-support of the constant sheaf on the line is the zero section. -/
theorem lineSupport_univ [Nontrivial k] :
    lineSupport k univ = {p | coord p = 0} := by
  ext p
  refine ⟨fun hp => by_contra fun hc => ?_,
    fun hc => mem_lineSupport p trivial fun z _ => by rw [show coord p = 0 from hc, zero_mul]⟩
  refine notMem_lineSupport ordConnected_univ p hc isOpen_univ trivial (fun x _ δ hδ => .inr ?_) hp
  rcases lt_or_gt_of_ne (show coord p ≠ 0 from hc) with hn | hp'
  · exact ⟨x + δ / 2, trivial, by rw [abs_lt]; constructor <;> linarith, by nlinarith⟩
  · exact ⟨x - δ / 2, trivial, by rw [abs_lt]; constructor <;> linarith, by nlinarith⟩

/-- Off the zero section the micro-support of `k_{0}` is the whole fibre over `0`; the zero
covector at `0` belongs to it too. -/
theorem mem_lineSupport_point_iff [Nontrivial k] (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hc : coord p ≠ 0 ∨ p.proj = 0) : p ∈ lineSupport k {0} ↔ p.proj = 0 := by
  refine ⟨fun hp => ?_, fun h => mem_lineSupport p h fun z hz => by
    rw [mem_singleton_iff.1 hz, h]; simp⟩
  rcases hc with hc | h0
  · by_contra hne
    refine notMem_lineSupport ordConnected_singleton p hc isOpen_compl_singleton hne
      (fun x hx δ hδ => .inl ?_) hp
    exact ⟨min δ |x|, lt_min hδ (abs_pos.2 hx), min_le_left _ _, fun z hz => by
      rw [mem_singleton_iff.1 hz, zero_sub, abs_neg]; exact min_le_right _ _⟩
  · exact h0

/-- For the closed half-line `[0, ∞)` only the covectors pointing into it occur over `0`. -/
theorem mem_lineSupport_halfLine_iff [Nontrivial k] (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hc : coord p ≠ 0) : p ∈ lineSupport k (Ici 0) ↔ p.proj = 0 ∧ 0 < coord p := by
  constructor
  · intro hp
    by_contra hne
    rcases lt_or_gt_of_ne hc with hn | hpos
    · refine notMem_lineSupport ordConnected_Ici p hc isOpen_univ trivial (fun x _ δ hδ => ?_) hp
      rcases lt_or_ge x 0 with hx | hx
      · exact .inl ⟨min δ (-x), lt_min hδ (neg_pos.2 hx), min_le_left _ _, fun z hz => by
          rw [abs_of_nonneg (by linarith [mem_Ici.1 hz])]
          linarith [min_le_right δ (-x), mem_Ici.1 hz]⟩
      · exact .inr ⟨x + δ / 2, mem_Ici.2 (by linarith), by rw [abs_lt]; constructor <;> linarith,
          by nlinarith⟩
    · rcases lt_trichotomy p.proj 0 with h | h | h
      · refine notMem_lineSupport ordConnected_Ici p hc isOpen_Iio h (fun x hx δ hδ => .inl ?_) hp
        exact ⟨min δ (-x), lt_min hδ (neg_pos.2 hx), min_le_left _ _, fun z hz => by
          rw [abs_of_nonneg (by linarith [mem_Ici.1 hz, mem_Iio.1 hx])]
          linarith [min_le_right δ (-x), mem_Ici.1 hz]⟩
      · exact hne ⟨h, hpos⟩
      · refine notMem_lineSupport ordConnected_Ici p hc isOpen_Ioi h (fun x hx δ hδ => .inr ?_) hp
        have hx' := mem_Ioi.1 hx
        refine ⟨x - min (δ / 2) (x / 2), mem_Ici.2 (by linarith [min_le_right (δ / 2) (x / 2)]),
          ?_, ?_⟩
        · rw [abs_lt]
          constructor <;>
            linarith [min_le_left (δ / 2) (x / 2), lt_min (half_pos hδ) (half_pos hx')]
        · nlinarith [lt_min (half_pos hδ) (half_pos hx')]
  · rintro ⟨h0, hpos⟩
    exact mem_lineSupport p (by rw [h0]; exact mem_Ici.2 le_rfl) fun z hz => by
      rw [h0, sub_zero]; exact mul_nonneg hpos.le hz

/-- The zero covectors over the half-line lie in its micro-support. -/
theorem zero_mem_lineSupport_halfLine [Nontrivial k] (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hc : coord p = 0) (hp : 0 ≤ p.proj) : p ∈ lineSupport k (Ici 0) :=
  mem_lineSupport p hp fun z _ => by rw [hc, zero_mul]

/-- Degrees other than zero are seen: the shifted sheaf `k_{0}[1]` has the whole fibre over `0`. -/
theorem mem_microSupport_point_shift [Nontrivial k] (p : Manifold.CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hp : p.proj = 0) :
    p ∈ microSupport 𝓘(ℝ, ℝ)
      (((DerivedCategory.singleFunctor _ 0).obj (lineSheaf k {0}))⟦(1 : ℤ)⟧) := by
  rw [microSupport_shift]
  exact (mem_lineSupport_point_iff p (.inr hp)).2 hp

end Line

section Bounded

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The stalk at `y` of the cohomology sheaf in degree `i`. -/
abbrev stalkHomology (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) (y : X) (i : ℤ) :
    ModuleCat.{u} k :=
  ((DerivedCategory.homologyFunctor _ i).obj F).presheaf.stalk y

/-- A sheaf in one degree is locally bounded. -/
theorem isLocallyBounded_single (F : TopCat.Sheaf (ModuleCat.{u} k) X) (n : ℤ) :
    IsLocallyBounded ((DerivedCategory.singleFunctor _ n).obj F) := by
  refine fun x => ⟨univ, univ_mem, n, n, fun y _ i hi => ?_⟩
  have h : IsZero ((DerivedCategory.homologyFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) i).obj
      ((DerivedCategory.singleFunctor _ n).obj F)) := by
    rcases hi with hi | hi
    · exact DerivedCategory.isZero_of_isGE _ n i hi
    · exact DerivedCategory.isZero_of_isLE _ n i hi
  exact (TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ y).map_isZero h

/-- On a locally compact space local boundedness is boundedness on every compact set, hence on
every relatively compact open set, as in the source. -/
theorem isLocallyBounded_iff_compact [LocallyCompactSpace X]
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    IsLocallyBounded F ↔ ∀ K : Set X, IsCompact K → ∃ a b : ℤ, ∀ y ∈ K, ∀ i,
      (i < a ∨ b < i) → IsZero (stalkHomology F y i) := by
  constructor
  · intro hF K hK
    choose U hU a b hab using hF
    obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover U fun x _ => hU x
    obtain ⟨a', ha'⟩ := (T.finite_toSet.image a).bddBelow
    obtain ⟨b', hb'⟩ := (T.finite_toSet.image b).bddAbove
    refine ⟨a', b', fun y hy i hi => ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hT hy)
    refine hab x y hyx i (hi.imp (fun h => h.trans_le (ha' ⟨x, hx, rfl⟩)) fun h => ?_)
    exact (hb' ⟨x, hx, rfl⟩).trans_lt h
  · intro h x
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    obtain ⟨a, b, hab⟩ := h K hK
    exact ⟨K, hx, a, b, hab⟩

end Bounded

section BoundedLine

variable {k : Type} [Ring k] [Nontrivial k]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of ℝ))]

/-- An object with cohomology at one point in every degree is not locally bounded. -/
theorem not_isLocallyBounded_const :
    ¬ IsLocallyBounded (splitObject fun _ : ℤ => lineSheaf k {0}) := fun h => by
  obtain ⟨U, hU, a, b, hab⟩ := h (0 : ℝ)
  obtain ⟨e⟩ := nonempty_stalkHomology_splitObject (fun _ : ℤ => lineSheaf k {0}) (0 : ℝ) (a - 1)
  exact (isZero_stalk_lineSheaf_point_iff (k := k) 0 0).1
    ((hab 0 (mem_of_mem_nhds hU) (a - 1) (.inl (by linarith))).of_iso e.symm) rfl

/-- Local boundedness is weaker than boundedness: `⊕ k_{n}[-n]` on the line is locally bounded. -/
theorem isLocallyBounded_spread :
    IsLocallyBounded (splitObject fun n : ℤ => lineSheaf k {(n : ℝ)}) := fun x => by
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ⌊x⌋ - 1, ⌊x⌋ + 2,
    fun y hy i hi => ?_⟩
  obtain ⟨e⟩ := nonempty_stalkHomology_splitObject (fun n : ℤ => lineSheaf k {(n : ℝ)}) y i
  refine ((isZero_stalk_lineSheaf_point_iff _ _).2 fun hyi => ?_).of_iso e
  have hy' := abs_lt.1 (by simpa [Real.dist_eq, hyi] using Metric.mem_ball.1 hy)
  rcases hi with hi | hi
  · have : (i : ℝ) + 2 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ ⌊x⌋)
    linarith [Int.floor_le x]
  · have : (⌊x⌋ : ℝ) + 3 ≤ (i : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ + 3 ≤ i)
    linarith [Int.lt_floor_add_one x]

/-- The same object is not bounded on the whole line. -/
theorem not_bounded_spread (a b : ℤ) :
    ∃ (y : ℝ) (i : ℤ), (i < a ∨ b < i) ∧
      ¬ IsZero (stalkHomology (splitObject fun n : ℤ => lineSheaf k {(n : ℝ)}) y i) := by
  refine ⟨((a - 1 : ℤ) : ℝ), a - 1, .inl (by linarith), fun h => ?_⟩
  obtain ⟨e⟩ := nonempty_stalkHomology_splitObject (fun n : ℤ => lineSheaf k {(n : ℝ)})
    ((a - 1 : ℤ) : ℝ) (a - 1)
  exact (isZero_stalk_lineSheaf_point_iff _ _).1 (h.of_iso e.symm) rfl

/-- Boundedness above is not enough: cohomology in all degrees `≤ 0` at one point is not locally
bounded. -/
theorem not_isLocallyBounded_below :
    ¬ IsLocallyBounded (splitObject fun n : ℤ => lineSheaf k {((max n 0 : ℤ) : ℝ)}) := fun h => by
  obtain ⟨U, hU, a, b, hab⟩ := h (0 : ℝ)
  obtain ⟨e⟩ := nonempty_stalkHomology_splitObject
    (fun n : ℤ => lineSheaf k {((max n 0 : ℤ) : ℝ)}) (0 : ℝ) (min a 0 - 1)
  refine (isZero_stalk_lineSheaf_point_iff (k := k) ((max (min a 0 - 1) 0 : ℤ) : ℝ) 0).1
    ((hab 0 (mem_of_mem_nhds hU) (min a 0 - 1) (.inl (by omega))).of_iso e.symm) ?_
  rw [max_eq_right (by omega)]
  simp

end BoundedLine

section InverseImage

attribute [local instance] pullback_preservesFiniteLimits pullback_additive

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

/-- The inverse image of a sheaf in degree zero is its sheaf inverse image in degree zero. -/
def derivedInverseImageSingleIso (f : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{u} k) Y) :
    (derivedInverseImage k f).obj ((DerivedCategory.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).obj F) :=
  (derivedInverseImage k f).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app F) ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (TopCat.Sheaf.pullback (ModuleCat.{u} k) f) (ComplexShape.up ℤ) 0).app F) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

/-- The stalk at `x` of the inverse image along `f` is the stalk at `f x`. -/
theorem nonempty_stalk_derivedInverseImage (f : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{u} k) Y)
    (x : X) :
    Nonempty (((DerivedCategory.homologyFunctor _ 0).obj ((derivedInverseImage k f).obj
      ((DerivedCategory.singleFunctor _ 0).obj F))).presheaf.stalk x ≅ F.presheaf.stalk (f x)) := by
  let G := (TopCat.Presheaf.pullback (ModuleCat.{u} k) f).obj F.obj
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} k) G
  exact ⟨(TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso
    ((DerivedCategory.homologyFunctor _ 0).mapIso (derivedInverseImageSingleIso f F) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _ ≪≫
      (TopCat.Sheaf.pullbackIso (ModuleCat.{u} k) f).app F) ≪≫
    (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) G))).symm ≪≫
    (TopCat.Presheaf.stalkPullbackIso (ModuleCat.{u} k) f F.obj x).symm⟩

/-- Inverse images of sheaves are concentrated in the same degree. -/
theorem isZero_homology_derivedInverseImage_single (f : X ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{u} k) Y) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((derivedInverseImage k f).obj
      ((DerivedCategory.singleFunctor _ 0).obj F))) := by
  refine IsZero.of_iso ?_
    ((DerivedCategory.homologyFunctor _ i).mapIso (derivedInverseImageSingleIso f F))
  rcases hi.lt_or_gt with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

end InverseImage

end

end MicrolocalSheaf.Sanity
