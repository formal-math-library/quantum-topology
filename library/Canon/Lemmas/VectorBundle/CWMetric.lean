/-
Continuous Riemannian metrics on vector bundles over CW complexes.
-/
import Canon.Lemmas.CWComplex.SkeletonGluing
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# A vector bundle over a CW complex has a continuous Riemannian metric

Let `E` be a real vector bundle with finite-dimensional model fibre `F` over a CW complex `X`. The
symmetric positive definite forms on a fibre form a convex set, nonempty by any trivialization, so
a continuous metric over a skeleton extends over each cell: near the sphere it is carried along the
radii in a trivialization, in the interior it is constant in a trivialization, and the pieces are
added with a partition of unity on the closed ball.

## Main results

* `Bundle.exists_section_extension`: one extension step, over a compact base.
* `Bundle.exists_continuous_section_of_cwComplex`: sections in convex sets that are the same in
  every trivialization.
* `Bundle.nonempty_continuousRiemannianMetric_of_cwComplex`: a continuous Riemannian metric.
-/

open Set Metric Topology

namespace Bundle

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

include F in
/-- The fibres of a vector bundle are topological additive groups. -/
theorem isTopologicalAddGroup_fibre (x : X) : IsTopologicalAddGroup (E x) :=
  IsInducing.topologicalAddGroup (VectorBundle.continuousLinearEquivAt ℝ F E x).toAddEquiv
    (VectorBundle.continuousLinearEquivAt ℝ F E x).toHomeomorph.isInducing

include F in
/-- Scalar multiplication is continuous on the fibres of a vector bundle. -/
theorem continuousSMul_fibre (x : X) : ContinuousSMul ℝ (E x) :=
  (VectorBundle.continuousLinearEquivAt ℝ F E x).toHomeomorph.isInducing.continuousSMul
    continuous_id (map_smul (VectorBundle.continuousLinearEquivAt ℝ F E x) _ _)

end Fibre

section Section

variable {X : Type*} [TopologicalSpace X] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {Fib : X → Type*} [∀ x, AddCommGroup (Fib x)] [∀ x, Module ℝ (Fib x)]
  [∀ x, TopologicalSpace (Fib x)] [TopologicalSpace (TotalSpace L Fib)] [FiberBundle L Fib]
  [VectorBundle ℝ L Fib]

variable (P : ∀ x, Set (Fib x)) {Q : Set L}

/-- **Extension step.** Let `P x` be convex sets in the fibres of a vector bundle that are the
same nonempty set `Q` in every trivialization. Over a compact Hausdorff space `D` mapped to the
base, a section in `P` given continuously on a closed set `S` extends continuously to `D`, when
`S` is a retract of an open neighbourhood of itself. -/
theorem exists_section_extension (hP : ∀ x, Convex ℝ (P x))
    (hQ : ∀ x₀ y, y ∈ (trivializationAt L Fib x₀).baseSet → ∀ φ,
      (trivializationAt L Fib x₀ ⟨y, φ⟩).2 ∈ Q ↔ φ ∈ P y)
    (hne : Q.Nonempty) {D : Type*} [TopologicalSpace D] [T2Space D]
    [CompactSpace D] (χ : C(D, X)) {S W : Set D} (hS : IsClosed S) (hW : IsOpen W) (hSW : S ⊆ W)
    (r : D → D) (hr : ContinuousOn r W) (hrW : MapsTo r W S) (hrS : EqOn r id S)
    (s : ∀ y, Fib (χ y)) (hs : ∀ y, s y ∈ P (χ y))
    (hc : ContinuousOn (fun y => TotalSpace.mk' L (χ y) (s y)) S) :
    ∃ t : ∀ y, Fib (χ y), (∀ y, t y ∈ P (χ y)) ∧
      Continuous (fun y => TotalSpace.mk' L (χ y) (t y)) ∧ ∀ y ∈ S, t y = s y := by
  obtain ⟨c₀, hc₀⟩ := hne
  classical
  let e : D → Trivialization L (π L Fib) := fun i => trivializationAt L Fib (χ i)
  have : ∀ i, (e i).IsLinear ℝ := fun i => trivialization_linear ℝ (e i)
  let U : D → Set D := fun i => χ ⁻¹' (e i).baseSet
  have hU : ∀ i, IsOpen (U i) := fun i => (e i).open_baseSet.preimage χ.continuous
  have hiU : ∀ i, i ∈ U i := fun i =>
    show χ i ∈ (e i).baseSet from mem_baseSet_trivializationAt L Fib (χ i)
  -- the neighbourhood of each point and the coordinates of the local extension on it
  let V : D → Set D := fun i => if i ∈ S then (W ∩ r ⁻¹' U i) ∩ U i else U i \ S
  have hV : ∀ i, IsOpen (V i) := fun i => by
    by_cases h : i ∈ S
    · simp only [V, if_pos h]
      exact (hr.isOpen_inter_preimage hW (hU i)).inter (hU i)
    · simp only [V, if_neg h]
      exact (hU i).sdiff hS
  have hiV : ∀ i, i ∈ V i := fun i => by
    by_cases h : i ∈ S
    · simp only [V, if_pos h]
      exact ⟨⟨hSW h, by simpa [hrS h] using hiU i⟩, hiU i⟩
    · simp only [V, if_neg h]
      exact ⟨hiU i, h⟩
  have hVU : ∀ i, V i ⊆ U i := fun i y hy => by
    by_cases h : i ∈ S
    · simp only [V, if_pos h] at hy
      exact hy.2
    · simp only [V, if_neg h] at hy
      exact hy.1
  let c : D → D → (L) := fun i y =>
    if i ∈ S then (e i ⟨χ (r y), s (r y)⟩).2 else c₀
  let t : ∀ i y : D, Fib (χ y) := fun i y => (e i).symm (χ y) (c i y)
  have ht : ∀ i y, y ∈ V i → t i y ∈ P (χ y) := by
    intro i y hy
    have hyU : χ y ∈ (e i).baseSet := hVU i hy
    rw [← hQ _ _ hyU, show (e i ⟨χ y, t i y⟩).2 = c i y by rw [(e i).apply_mk_symm hyU]]
    by_cases h : i ∈ S
    · simp only [V, if_pos h] at hy
      simp only [c, if_pos h]
      exact (hQ _ _ hy.1.2 _).2 (hs _)
    · simp only [c, if_neg h]
      exact hc₀
  have hct : ∀ i, ContinuousOn (fun y =>
      TotalSpace.mk' L (E := Fib) (χ y) (t i y)) (V i) := by
    intro i
    have hcc : ContinuousOn (c i) (V i) := by
      by_cases h : i ∈ S
      · simp only [c, if_pos h, V]
        refine continuous_snd.comp_continuousOn ((e i).continuousOn.comp ?_ fun y hy =>
          (e i).mem_source.2 hy.1.2)
        exact (hc.comp hr hrW).mono fun y hy => hy.1.1
      · simp only [c, if_neg h]
        exact continuousOn_const
    refine (((e i).toOpenPartialHomeomorph.continuousOn_symm.comp
      (χ.continuous.continuousOn.prodMk hcc) fun y hy =>
        (e i).mem_target.2 (hVU i hy)).congr fun y hy => ?_)
    exact (e i).mk_symm (hVU i hy) _
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV
    fun y _ => mem_iUnion.2 ⟨y, hiV y⟩
  refine ⟨fun y => ∑ᶠ i, ρ i y • t i y, fun y => ?_, ?_, fun y hy => ?_⟩
  · refine ρ.finsum_smul_mem_convex (g := fun i _ => t i y) (mem_univ y) (fun i hi => ?_)
      (hP (χ y))
    exact ht i y (hρ i (subset_tsupport _ hi))
  · refine continuous_iff_continuousAt.2 fun y₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨χ.continuous.continuousAt, ?_⟩
    have hsum : ContinuousOn
        (fun y => ∑ᶠ i, ρ i y • (e y₀).linearMapAt ℝ (χ y) (t i y)) (U y₀) := by
      intro y hy
      obtain ⟨I, hI⟩ := ρ.locallyFinite.exists_finset_support y
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (f := fun y => ∑ i ∈ I, ρ i y • (e y₀).linearMapAt ℝ (χ y) (t i y)) ?_
        ((hI.mono fun z hz => ?_).filter_mono nhdsWithin_le_nhds) ?_
      · refine ContinuousAt.continuousWithinAt (tendsto_finsetSum _ fun i _ => ?_)
        by_cases hi : y ∈ tsupport (ρ i)
        · refine ((ρ i).continuous.continuousAt).smul ?_
          have hy' : V i ∩ U y₀ ∈ nhds y := ((hV i).inter (hU y₀)).mem_nhds ⟨hρ i hi, hy⟩
          refine (ContinuousOn.congr
            (f := fun z => (e y₀ (TotalSpace.mk' L (E := Fib) (χ z) (t i z))).2)
            ?_ fun z hz => by rw [(e y₀).coe_linearMapAt_of_mem hz.2]).continuousAt hy'
          exact continuous_snd.comp_continuousOn ((e y₀).continuousOn.comp
            ((hct i).mono inter_subset_left) fun z hz => (e y₀).mem_source.2 hz.2)
        · refine (continuousAt_const (y := (0 : L))).congr ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hi] with z hz
          simp [show ρ i z = 0 from hz]
      · exact finsum_eq_sum_of_support_subset _ ((Function.support_smul_subset_left _ _).trans hz)
      · exact finsum_eq_sum_of_support_subset _
          ((Function.support_smul_subset_left _ _).trans hI.self_of_nhds)
    refine ((hsum.continuousAt ((hU y₀).mem_nhds (hiU y₀))).congr ?_)
    filter_upwards [(hU y₀).mem_nhds (hiU y₀)] with y hy
    rw [← congr_fun ((e y₀).coe_linearMapAt_of_mem (R := ℝ) hy),
      map_finsum _ (f := fun i => ρ i y •
          t i y) ((ρ.locallyFinite.point_finite y).subset (Function.support_smul_subset_left _ _))]
    simp
  · refine mem_singleton_iff.1 (ρ.finsum_smul_mem_convex (g := fun i _ => t i y) (mem_univ y)
      (fun i hi => ?_) (convex_singleton _))
    have hyV : y ∈ V i := hρ i (subset_tsupport _ hi)
    have hiS : i ∈ S := by
      by_contra h
      simp only [V, if_neg h] at hyV
      exact hyV.2 hy
    simp only [mem_singleton_iff, t, c, if_pos hiS]
    have hyU : χ y ∈ (e i).baseSet := hVU i hyV
    rw [show r y = y from hrS hy]
    exact (e i).symm_apply_apply_mk hyU _

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]

/-- Sections in convex sets that are the same in every trivialization exist over a CW
complex. -/
theorem exists_continuous_section_of_cwComplex (hP : ∀ x, Convex ℝ (P x))
    (hQ : ∀ x₀ y, y ∈ (trivializationAt L Fib x₀).baseSet → ∀ φ,
      (trivializationAt L Fib x₀ ⟨y, φ⟩).2 ∈ Q ↔ φ ∈ P y)
    (hne : Q.Nonempty) :
    ∃ g : ∀ x, Fib x, (∀ x, g x ∈ P x) ∧ Continuous (fun x => TotalSpace.mk' L x (g x)) := by
  classical
  let Good (x : X) := {φ : Fib x // φ ∈ P x}
  let Sk (n : ℕ) : Set X := RelCWComplex.skeletonLT (Set.univ : Set X) n
  let Cts (n : ℕ) (g : ∀ x, Good x) : Prop :=
    ContinuousOn (fun x => TotalSpace.mk' (L) x (g x).1) (Sk n)
  have hbase : ∀ x, Nonempty (Good x) := fun x => by
    obtain ⟨c₀, hc₀⟩ := hne
    have hx := mem_baseSet_trivializationAt L Fib x
    exact ⟨⟨_, (hQ x x hx ((trivializationAt L Fib x).symm x c₀)).1 (by
      rwa [(trivializationAt L Fib x).apply_mk_symm hx])⟩⟩
  have h0 : ∃ g, Cts 0 g := ⟨fun x => (hbase x).some, by
    simp [Cts, Sk, CWComplex.skeletonLT_zero_eq_empty]⟩
  have step : ∀ n (g : {g // Cts n g}), ∃ g' : {g // Cts (n + 1) g}, ∀ x ∈ Sk n, g'.1 x =
      g.1 x := by
    rintro n ⟨g, hg⟩
    let B : Set (Fin n → ℝ) := closedBall 0 1
    have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let χ (i : RelCWComplex.cell (Set.univ : Set X) n) : C(B, X) :=
      ⟨B.domRestrict (RelCWComplex.map n i), (RelCWComplex.continuousOn n i).domRestrict⟩
    let S : Set B := Subtype.val ⁻¹' sphere 0 1
    let W : Set B := {y | (y : Fin n → ℝ) ≠ 0}
    let r : B → B := fun y => if h : (y : Fin n → ℝ) = 0 then y else
      ⟨‖(y : Fin n → ℝ)‖⁻¹ • y, by simp [B, norm_smul, h]⟩
    have hχS : ∀ i, MapsTo (χ i) S (Sk n) := fun i y hy =>
      RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨y, hy, rfl⟩
    choose t ht htc hts using fun i => exists_section_extension P hP hQ hne (χ i)
      (isClosed_sphere.preimage continuous_subtype_val)
      (isOpen_ne.preimage continuous_subtype_val)
      (fun y hy h => ne_zero_of_mem_unit_sphere ⟨_, hy⟩ h) r
      (by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
          (f := fun y : B => ‖(y : Fin n → ℝ)‖⁻¹ • (y : Fin n → ℝ)) ?_ fun y (hy : _ ≠ _) => ?_)
        · exact ((continuous_norm.comp continuous_subtype_val).continuousOn.inv₀
            fun y hy => norm_ne_zero_iff.2 hy).smul continuous_subtype_val.continuousOn
        · simp [r, hy])
      (fun y (hy : _ ≠ _) => by simp [r, hy, norm_smul])
      (fun y hy => by
        have h1 : ‖(y : Fin n → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 hy
        have h0 : (y : Fin n → ℝ) ≠ 0 := fun h => by simp [h] at h1
        simp [r, h0, h1])
      (fun y => (g (χ i y)).1) (fun y => (g (χ i y)).2)
      (hg.comp (χ i).continuous.continuousOn (hχS i))
    obtain ⟨f, hfB, hfC⟩ := RelCWComplex.exists_continuousMap_skeletonLT_succ n
      ⟨fun x : Sk n => TotalSpace.mk' (L)
        (E := Fib) x (g x).1, hg.domRestrict⟩
      (fun i => ⟨_, htc i⟩) fun i x hx => by
        simp only [ContinuousMap.coe_mk, hts i x hx]
        rfl
    have key : ∀ x, ∃ φ : Good x, (∀ h : x ∈ Sk (n + 1), f ⟨x, h⟩ = ⟨x, φ.1⟩) ∧
        (x ∈ Sk n → φ = g x) := by
      intro x
      by_cases hx : x ∈ Sk n
      · exact ⟨g x, fun _ => hfB x hx, fun _ => rfl⟩
      by_cases hx' : x ∈ Sk (n + 1)
      · have : x ∈ Sk n ∪ ⋃ i, RelCWComplex.closedCell (C := (Set.univ : Set X)) n i := by
          rw [show Sk n = _ from rfl,
            RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
          exact hx'
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (this.resolve_left hx)
        exact ⟨⟨t i ⟨y, hy⟩, ht i ⟨y, hy⟩⟩, fun _ => hfC i ⟨y, hy⟩, fun h => absurd h hx⟩
      · exact ⟨g x, fun h => absurd h hx', fun _ => rfl⟩
    choose g' hg' hgg using key
    refine ⟨⟨g', ?_⟩, fun x hx => hgg x hx⟩
    exact continuousOn_iff_continuous_domRestrict.2
      (f.continuous.congr fun x => hg' x.1 x.2)
  choose next hnext using step
  let seq : ∀ n, {g : ∀ x, Good x // Cts n g} :=
    fun n => Nat.rec ⟨h0.choose, h0.choose_spec⟩ next n
  have hseq : ∀ n m, n ≤ m → ∀ x ∈ Sk n, (seq m).1 x = (seq n).1 x := fun n m h => by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih => exact fun x hx => (hnext m (seq m) x
        (RelCWComplex.skeletonLT_mono (by exact_mod_cast hm) hx)).trans (ih x hx)
  have hcover : ∀ x, ∃ n, x ∈ Sk n := fun x => by
    obtain ⟨n, j, hj⟩ : ∃ n j, x ∈ RelCWComplex.openCell (C := (Set.univ : Set X)) n j := by
      simpa using (Set.ext_iff.1 (CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X)))
        x).2 (mem_univ x)
    exact ⟨n + 1, RelCWComplex.openCell_subset_skeletonLT n j hj⟩
  choose N hN using hcover
  let g : ∀ x, Good x := fun x => (seq (N x)).1 x
  have hgn : ∀ n, ∀ x ∈ Sk n, g x = (seq n).1 x := fun n x hx => by
    rcases le_total n (N x) with h | h
    · exact hseq n _ h x hx
    · exact (hseq _ n h x (hN x)).symm
  refine ⟨fun x => (g x).1, fun x => (g x).2, continuous_iff_isClosed.2 fun A hA => ?_⟩
  rw [CWComplex.closed (Set.univ : Set X) _ (subset_univ _)]
  intro n j
  have hcn : ContinuousOn (fun x => TotalSpace.mk' (L) x (g x).1)
      (RelCWComplex.closedCell (C := (Set.univ : Set X)) n j) :=
    (((seq (n + 1)).2.congr fun x hx => by rw [hgn (n + 1) x hx]).mono
      (RelCWComplex.closedCell_subset_skeletonLT n j))
  rw [inter_comm]
  exact hcn.preimage_isClosed_of_isClosed RelCWComplex.isClosed_closedCell hA

end Section

section Forms

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [AddCommGroup W]
  [Module ℝ W] [TopologicalSpace W]

/-- The positive definite symmetric forms form a convex set. -/
theorem convex_posDef [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] :
    Convex ℝ {φ : V →L[ℝ] V →L[ℝ] ℝ |
      (∀ v w, φ v w = φ w v) ∧ ∀ v, v ≠ 0 → 0 < φ v v} := by
  rintro φ ⟨hs, hp⟩ ψ ⟨hs', hp'⟩ a b ha hb hab
  refine ⟨fun v w => by simp [hs v w, hs' v w], fun v hv => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simpa [show b = 1 by linarith] using hp' v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp v hv)) (mul_nonneg hb (hp' v hv).le)

end Forms

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] in
/-- In the trivialization of the bundle of bilinear forms, a form is positive definite and
symmetric exactly when it is so on the fibre. -/
theorem posDef_coord_iff {x₀ y : X} (hy : y ∈ (trivializationAt F E x₀).baseSet)
    (φ : E y →L[ℝ] E y →L[ℝ] ℝ) :
    ((∀ v w, (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) x₀ ⟨y,
        φ⟩).2 v w =
        (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) x₀ ⟨y, φ⟩).2 w v) ∧
      ∀ v, v ≠ 0 → 0 <
        (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) x₀ ⟨y, φ⟩).2 v v) ↔
      ((∀ v w, φ v w = φ w v) ∧ ∀ v, v ≠ 0 → 0 < φ v v) := by
  let c := (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) x₀ ⟨y, φ⟩).2
  let e := (trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy
  have hc : ∀ v w, c v w = φ (e.symm v) (e.symm w) := fun v w => by
    simp only [c, hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hy hy (mem_univ _)]
    simp [e]
  simp only [show (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x => E x →L[ℝ] E x →L[ℝ] ℝ) x₀ ⟨y,
      φ⟩).2 = c from rfl]
  constructor
  · refine fun ⟨hs, hp⟩ => ⟨fun v w => ?_, fun v hv => ?_⟩
    · simpa [hc] using hs (e v) (e w)
    · simpa [hc] using hp (e v) (by simpa using hv)
  · refine fun ⟨hs, hp⟩ => ⟨fun v w => ?_, fun v hv => ?_⟩
    · simpa [hc] using hs (e.symm v) (e.symm w)
    · simpa [hc] using hp (e.symm v) (by simpa using hv)

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
-- instances on bundles of bilinear forms are slow to find
/-- A vector bundle over a CW complex has a continuous Riemannian metric. -/
theorem nonempty_continuousRiemannianMetric_of_cwComplex :
    Nonempty (ContinuousRiemannianMetric F E) := by
  obtain ⟨g, hg, hc⟩ := exists_continuous_section_of_cwComplex
    (L := F →L[ℝ] F →L[ℝ] ℝ) (Fib := fun x => E x →L[ℝ] E x →L[ℝ] ℝ)
    (fun x => {φ | (∀ v w, φ v w = φ w v) ∧ ∀ v, v ≠ 0 → 0 < φ v v})
    (Q := {c | (∀ v w, c v w = c w v) ∧ ∀ v, v ≠ 0 → 0 < c v v})
    (fun _ => convex_posDef)
    (fun x₀ y hy φ => posDef_coord_iff (E := E) (F := F) (x₀ := x₀) (y := y)
      (show y ∈ (trivializationAt F E x₀).baseSet ∩
        ((trivializationAt F E x₀).baseSet ∩ Set.univ) from hy).1 φ)
    ⟨innerSL ℝ, fun v w => real_inner_comm w v, fun v hv => real_inner_self_pos.2 hv⟩
  refine ⟨⟨g, fun x => (hg x).1, fun x => (hg x).2, fun x => ?_, hc⟩⟩
  let e := VectorBundle.continuousLinearEquivAt ℝ F E x
  let q : F → ℝ := fun w => g x (e.symm w) (e.symm w)
  have hq : Continuous q :=
    (e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (g x)).continuous₂.comp
      (continuous_id.prodMk continuous_id)
  have hbd : Bornology.IsVonNBounded ℝ {w : F | q w < 1} := by
    rw [NormedSpace.isVonNBounded_iff']
    rcases subsingleton_or_nontrivial F with hF | hF
    · exact ⟨0, fun w _ => by simp [Subsingleton.elim w 0]⟩
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hq.continuousOn
    have hu0 : 0 < q u := (hg x).2 _ (by
      simpa using norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hu]; exact one_ne_zero))
    refine ⟨max 1 (q u)⁻¹, fun w hw => ?_⟩
    rcases le_or_gt ‖w‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    have hw0 : 0 < ‖w‖ := zero_lt_one.trans h
    have hm : q u ≤ q (‖w‖⁻¹ • w) :=
      hmin (mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hw0.ne']))
    have hq' : q (‖w‖⁻¹ • w) = (‖w‖ ^ 2)⁻¹ * q w := by
      simp only [q, map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hq', le_inv_mul_iff₀ (pow_pos hw0 2)] at hm
    refine le_max_of_le_right ?_
    rw [← one_div, le_div_iff₀ hu0]
    nlinarith [hw.out]
  refine Bornology.IsVonNBounded.subset ?_ (hbd.image (e.symm : F →L[ℝ] E x))
  exact fun v hv => ⟨e v, by simpa [q] using hv, e.symm_apply_apply v⟩

end Bundle
