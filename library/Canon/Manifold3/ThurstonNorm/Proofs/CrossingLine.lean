/-
The lines over the corners of the lift of a transverse pair are absolute extensors.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.PairLift
import Canon.Bridge.Proofs.Surface.UniversalCoverExtensor
import Canon.Lemmas.Topology.LineOrCircle
import Canon.Lemmas.Topology.SliceChart

/-!
# The lines over the corners

The preimage of a corner under the lift of a transverse pair is a one-manifold with boundary.  A
component of it that is no circle is a retract of the real line, the curve got by attaching open
collars at its ends, so it is an absolute extensor.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.tietzeExtension_of_not_circle`
* `Canon.IsTopologicalManifoldWithBoundary.exists_arc_of_compactSpace`
* `Circle.IsTransversePair.tietzeExtension_line`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter Topology

universe u

namespace Canon

/-- The curve got from a connected one-manifold with boundary that is no circle by attaching open
collars at its ends is a line. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_homeomorph_collarExtension_real {V : Type*}
    [TopologicalSpace V] [ConnectedSpace V] (h : IsTopologicalManifoldWithBoundary 1 V)
    (hV : ¬ Nonempty (V ≃ₜ Circle)) : Nonempty (OpenCollarExtension 1 V ≃ₜ ℝ) := by
  have := h.t2Space
  have := h.secondCountable
  let := OpenCollarExtension.chartedSpace h
  have : PreconnectedSpace (OpenCollarExtension 1 V) := OpenCollarExtension.preconnectedSpace
  have : ConnectedSpace (OpenCollarExtension 1 V) :=
    { toNonempty := ⟨OpenCollarExtension.incl 1 V (Classical.arbitrary V)⟩ }
  have : SecondCountableTopology (OpenCollarExtension 1 V) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have harc : ∀ p : OpenCollarExtension 1 V,
      ∃ g : ℝ → OpenCollarExtension 1 V, IsOpenEmbedding g ∧ p ∈ range g := fun p => by
    let c := chartAt (EuclideanSpace ℝ (Fin 1)) p
    let φ : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
    let d := c.trans φ.toOpenPartialHomeomorph
    have hd : p ∈ d.source := ⟨mem_chart_source _ p, trivial⟩
    obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 d.open_target (d p) (d.map_source hd)
    let ν : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall (d p) r
    have hνs : ν.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hνt : ν.target = Metric.ball (d p) r := OpenPartialHomeomorph.univBall_target _ hr
    let k := ν.trans d.symm
    have hks : k.source = univ := by
      have hsrc : ∀ t, t ∈ ν.source := fun t => by rw [hνs]; exact mem_univ t
      exact eq_univ_of_forall fun t => ⟨hsrc t, hrT (hνt ▸ ν.map_source (hsrc t))⟩
    refine ⟨k, k.isOpenEmbedding hks, 0, ?_⟩
    show d.symm (ν 0) = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, d.left_inv hd]
  refine (OpenArc.nonempty_homeomorph_real_or_circle harc).resolve_right ?_
  rintro ⟨e⟩
  rcases (manifoldBoundary 1 V).eq_empty_or_nonempty with hb | hb
  · refine hV ⟨Homeomorph.trans ?_ e⟩
    refine
      { toFun := OpenCollarExtension.incl 1 V
        invFun := fun p => p.1.1
        left_inv := fun x => rfl
        right_inv := fun p => ?_
        continuous_toFun := (OpenCollarExtension.incl 1 V).continuous
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
    rcases p.2 with ht | ⟨hb', -⟩
    · exact Subtype.ext (Prod.ext rfl ht.symm)
    · exact (hb.subset hb').elim
  · exact not_compactSpace_iff.2 (OpenCollarExtension.noncompactSpace hb) e.symm.compactSpace

/-- A connected one-manifold with boundary that is no circle is an absolute extensor. -/
theorem IsTopologicalManifoldWithBoundary.tietzeExtension_of_not_circle {V : Type*}
    [TopologicalSpace V] [ConnectedSpace V] (h : IsTopologicalManifoldWithBoundary 1 V)
    (hV : ¬ Nonempty (V ≃ₜ Circle)) : TietzeExtension.{u} V := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_collarExtension_real hV
  have : TietzeExtension.{u} (OpenCollarExtension 1 V) := .of_homeo e
  exact .of_retract (OpenCollarExtension.incl 1 V)
    (OpenCollarExtension.homotopyEquiv 1 V).toFun (ContinuousMap.ext fun _ => rfl)

/-- A compact connected one-manifold with boundary that is no circle is an arc whose ends are its
boundary. -/
theorem IsTopologicalManifoldWithBoundary.exists_arc_of_compactSpace {V : Type*}
    [TopologicalSpace V] [ConnectedSpace V] [CompactSpace V]
    (h : IsTopologicalManifoldWithBoundary 1 V) (hV : ¬ Nonempty (V ≃ₜ Circle)) :
    ∃ c : ℝ → V, ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧ c '' Icc 0 1 = univ ∧
      c 0 ∈ manifoldBoundary 1 V ∧ c 1 ∈ manifoldBoundary 1 V ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ manifoldInterior 1 V := by
  have := h.t2Space
  obtain ⟨e⟩ := h.nonempty_homeomorph_collarExtension_real hV
  set ι := OpenCollarExtension.incl 1 V
  have hι : IsClosedEmbedding ι := OpenCollarExtension.isClosedEmbedding_incl
  set S := e '' range ι
  obtain ⟨a, b, hS⟩ : ∃ a b, S = Icc a b := ⟨_, _, eq_Icc_of_connected_compact
    ⟨(range_nonempty _).image e,
      (isPreconnected_range ι.continuous).image _ e.continuous.continuousOn⟩
    ((isCompact_range ι.continuous).image e.continuous)⟩
  have hint : ∀ x, x ∈ manifoldInterior 1 V ↔ e (ι x) ∈ Ioo a b := fun x => by
    rw [← interior_Icc, ← hS, ← e.image_interior, OpenCollarExtension.interior_range_incl,
      e.injective.mem_set_image, hι.injective.mem_set_image]
  have hab : a < b := by
    obtain ⟨x, hx⟩ := h.dense_manifoldInterior.nonempty
    exact ((hint x).1 hx).1.trans ((hint x).1 hx).2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  set c : ℝ → V := fun t => (e.symm (a + t * (b - a))).1.1
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, e (ι (c t)) = a + t * (b - a) := fun t ht => by
    obtain ⟨_, ⟨x, rfl⟩, hy⟩ := hS.ge (hmem t ht)
    have : c t = x := by
      show (e.symm (a + t * (b - a))).1.1 = x
      rw [← hy, e.symm_apply_apply]
      rfl
    rw [this, hy]
  refine ⟨c, (continuous_fst.comp (continuous_subtype_val.comp (e.symm.continuous.comp
    (by fun_prop)))).continuousOn, fun s hs t ht hst => ?_, eq_univ_of_forall fun x => ?_,
    fun hi => ?_, fun hi => ?_, fun t ht => (hint _).2 ?_⟩
  · have := congrArg (fun x => e (ι x)) hst
    rw [hc s hs, hc t ht] at this
    exact mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel this)
  · obtain ⟨h1, h2⟩ := hS.le (mem_image_of_mem e (mem_range_self x))
    have ht : (e (ι x) - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine ⟨_, ht, hι.injective (e.injective ?_)⟩
    rw [hc _ ht, div_mul_cancel₀ _ (sub_pos.2 hab).ne']
    ring
  · have := (hint _).1 hi
    rw [hc 0 (left_mem_Icc.2 zero_le_one)] at this
    linarith [this.1]
  · have := (hint _).1 hi
    rw [hc 1 (right_mem_Icc.2 zero_le_one)] at this
    linarith [this.2]
  · rw [hc t (Ioo_subset_Icc_self ht)]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

end Canon

namespace Circle

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {X : Type*} [TopologicalSpace X]

/-- The preimage of a corner is a one-manifold with boundary. -/
private theorem isManifold_corner [T2Space X] [SecondCountableTopology X] {f g : C(N, Circle)}
    (h : IsTransversePair f g) {π' : X → N} (hπ : IsLocalHomeomorph π') (τ : C(X, ℝ × ℝ))
    (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) (z : ℤ × ℤ) :
    Canon.IsTopologicalManifoldWithBoundary 1 (τ ⁻¹' {Topology.Grid.corner z}) := by
  refine ⟨inferInstance, inferInstance, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨e, i, k, hxe, hik, hi, hk, he⟩ := h.exists_cornerChart hπ τ hf hg (x := x) hx
  have hax : ∀ q : EuclideanHalfSpace 3, q.val i = 0 → q.val k = 0 →
      q.val = q.val 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun q h1 h2 => by
    ext l
    have hl : l = 0 ∨ l = i ∨ l = k := by
      revert hik hi hk
      fin_cases l <;> fin_cases i <;> fin_cases k <;> simp
    rcases hl with rfl | rfl | rfl <;> simp_all
  let A : C(EuclideanHalfSpace 1, EuclideanHalfSpace 3) :=
    ⟨fun t => ⟨t.val 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simpa using t.2⟩,
      by fun_prop⟩
  let B : C(EuclideanHalfSpace 3, EuclideanHalfSpace 1) :=
    ⟨fun q => ⟨q.val 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simpa using q.2⟩,
      by fun_prop⟩
  have hBA : ∀ t, B (A t) = t := fun t => Subtype.ext (by
    ext l
    fin_cases l
    simp [A, B])
  obtain ⟨c, hc, -⟩ := e.exists_sliceChart (S := τ ⁻¹' {Topology.Grid.corner z}) A B hBA
    (fun y hy => (he y hy).trans ⟨fun h => Subtype.ext (by
      rw [hax _ h.1 h.2]
      simp [A, B]), fun h => by
      rw [← h]
      simp [A, hi, hk]⟩) (x := ⟨x, hx⟩) hxe
  exact ⟨c, hc⟩

/-- **The lines over the corners are absolute extensors**, unless they are circles. -/
theorem IsTransversePair.tietzeExtension_line [T2Space X] [SecondCountableTopology X]
    {f g : C(N, Circle)} (h : IsTransversePair f g) {π' : X → N} (hπ : IsLocalHomeomorph π')
    (τ : C(X, ℝ × ℝ)) (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) {z : ℤ × ℤ} {x : X}
    (hx : τ x = Topology.Grid.corner z)
    (hcirc : ¬ Nonempty (connectedComponentIn (τ ⁻¹' {τ x}) x ≃ₜ Circle)) :
    TietzeExtension.{u} (connectedComponentIn (τ ⁻¹' {τ x}) x) := by
  rw [hx] at hcirc ⊢
  have hT := isManifold_corner h hπ τ hf hg z
  have := (h.isRegular_lift hπ τ hf hg).locallyConnectedSpace_corner z
  have hxT : x ∈ τ ⁻¹' {Topology.Grid.corner z} := hx
  have : ConnectedSpace (connectedComponentIn (τ ⁻¹' {Topology.Grid.corner z}) x) :=
    Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hxT)
  refine Canon.IsTopologicalManifoldWithBoundary.tietzeExtension_of_not_circle
    ⟨inferInstance, inferInstance, fun y => ?_⟩ hcirc
  obtain ⟨c, hc⟩ := hT.exists_chart ⟨y.1, connectedComponentIn_subset _ _ y.2⟩
  -- the component is open in the preimage of the corner
  have hemb : IsOpenEmbedding
      (Set.inclusion (connectedComponentIn_subset (τ ⁻¹' {Topology.Grid.corner z}) x)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert isOpen_connectedComponent (x := (⟨x, hxT⟩ : τ ⁻¹' {Topology.Grid.corner z}))
    rw [connectedComponentIn_eq_image hxT]
    ext w
    simp
    exact fun _ => w.2
  have hne : Nonempty (connectedComponentIn (τ ⁻¹' {Topology.Grid.corner z}) x) := ⟨y⟩
  exact ⟨(hemb.toOpenPartialHomeomorph _).trans c, ⟨trivial, hc⟩⟩

end Circle
