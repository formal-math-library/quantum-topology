/-
Proper functions on a connected surface with a connected sublevel set.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.FiniteGeneration.SublevelBordism

/-!
# Connected sublevel sets

A connected surface without boundary has, around every compact set, a compact connected domain
with smooth boundary: a sublevel set, at a regular value, of a smooth function with compact
sublevel sets.  A sublevel set of an arbitrary such function need not be connected, but at a
regular value it has finitely many components, and the components that miss the given compact
set are removed by raising the function on them.

The finiteness is read off an oriented surface mapped onto the given one by a proper local
diffeomorphism, where a sublevel set at a regular value is the image of a bordism
(`Surface.LevelCollar.exists_bordism_preimage_Iic`); the surface itself need not be orientable.

## Main results

* `IsCompact.exists_isConnected_superset_bddAbove`: in a path-connected, locally connected space
  a compact set lies in a connected set on which a given continuous function is bounded above.
* `isCompact_range_diff_connectedComponentIn`: in the image of a compact space with finitely many
  components, the complement of a component is compact.
* `Manifold.mfderiv_comp_ne_zero_of_isLocalDiffeomorphAt`: a real function with non-zero
  differential at a point keeps this property when composed with a local diffeomorphism.
* `Surface.isCompact_preimage_Iic_diff_connectedComponentIn`: in a sublevel set at a regular
  value, the complement of a component is compact.
* `Surface.exists_connected_sublevel`: the function with a connected sublevel set.
-/

open scoped Manifold ContDiff Topology
open Set Function

/-- In a path-connected, locally connected space, every compact set lies in a connected set on
which a given continuous real function is bounded above. -/
theorem IsCompact.exists_isConnected_superset_bddAbove {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyConnectedSpace X] {f : X → ℝ} (hf : Continuous f) {K : Set X}
    (hK : IsCompact K) : ∃ S : Set X, IsConnected S ∧ K ⊆ S ∧ BddAbove (f '' S) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  -- a path from the base point to `y`, and a connected open set around `y` where `f` is bounded
  let γ : ∀ y : X, Path x₀ y := fun y => PathConnectedSpace.somePath x₀ y
  let V : X → Set X := fun y => connectedComponentIn (f ⁻¹' Iio (f y + 1)) y
  have hyV : ∀ y, y ∈ f ⁻¹' Iio (f y + 1) := fun y => lt_add_one (f y)
  have hVo : ∀ y, IsOpen (V y) := fun y => (isOpen_Iio.preimage hf).connectedComponentIn
  have hVy : ∀ y, y ∈ V y := fun y => mem_connectedComponentIn (hyV y)
  have hVc : ∀ y, IsPreconnected (V y) := fun y => isPreconnected_connectedComponentIn
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover V fun y _ => (hVo y).mem_nhds (hVy y)
  have hpre : ∀ y, IsPreconnected (range (γ y) ∪ V y) := fun y =>
    (isPreconnected_range (γ y).continuous).union y ⟨1, (γ y).target⟩ (hVy y) (hVc y)
  refine ⟨{x₀} ∪ ⋃ y ∈ t, (range (γ y) ∪ V y), ⟨⟨x₀, Or.inl rfl⟩, ?_⟩,
    ht.trans ((iUnion₂_mono fun y _ => subset_union_right).trans subset_union_right), ?_⟩
  · refine isPreconnected_of_forall x₀ ?_
    rintro z (hz | hz)
    · exact ⟨{x₀}, subset_union_left, rfl, hz, isPreconnected_singleton⟩
    · obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
      exact ⟨range (γ y) ∪ V y, fun z hz => Or.inr (mem_iUnion₂.2 ⟨y, hy, hz⟩),
        Or.inl ⟨0, (γ y).source⟩, hz, hpre y⟩
  · rw [image_union, image_singleton, image_iUnion₂]
    refine bddAbove_singleton.union ((t.finite_toSet.bddAbove_biUnion).2 fun y _ => ?_)
    rw [image_union]
    refine ((isCompact_range (γ y).continuous).image hf).bddAbove.union ⟨f y + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ f ⁻¹' Iio (f y + 1) := connectedComponentIn_subset _ _ hz
    exact le_of_lt h1

/-- In the image of a compact space with finitely many connected components under a continuous
map, the complement of a connected component is compact. -/
theorem isCompact_range_diff_connectedComponentIn {W X : Type*} [TopologicalSpace W]
    [CompactSpace W] [Finite (ConnectedComponents W)] [TopologicalSpace X] {q : W → X}
    (hq : Continuous q) (x : X) :
    IsCompact (range q \ connectedComponentIn (range q) x) := by
  -- the preimage of the component is a union of components of `W`
  have hsat : ∀ w w' : W, (w : ConnectedComponents W) = w' →
      q w ∈ connectedComponentIn (range q) x → q w' ∈ connectedComponentIn (range q) x := by
    intro w w' hww hw
    rw [connectedComponentIn_eq hw]
    have h1 : w' ∈ connectedComponent w := ConnectedComponents.coe_eq_coe'.1 hww.symm
    exact (isPreconnected_connectedComponent.image q hq.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem q mem_connectedComponent) (image_subset_range q _) (mem_image_of_mem q h1)
  -- so its complement is closed
  have hT : IsClosed (q ⁻¹' (connectedComponentIn (range q) x))ᶜ := by
    have h1 : (q ⁻¹' (connectedComponentIn (range q) x))ᶜ =
        ⋃ c ∈ ((↑) : W → ConnectedComponents W) '' (q ⁻¹' (connectedComponentIn (range q) x))ᶜ,
          ((↑) : W → ConnectedComponents W) ⁻¹' {c} := by
      ext w
      simp only [mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop, mem_image, mem_compl_iff]
      constructor
      · intro hw
        exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w', hw', rfl⟩, hww⟩ hw
        exact hw' (hsat w w' hww hw)
    rw [h1]
    refine (toFinite _).isClosed_biUnion fun c _ => ?_
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have h2 : range q \ connectedComponentIn (range q) x =
      q '' (q ⁻¹' (connectedComponentIn (range q) x))ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨w, rfl⟩, hw⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_range_self w, hw⟩
  rw [h2]
  exact hT.isCompact.image hq

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A real function whose differential at `p x` is not zero, composed with a local
diffeomorphism `p` at `x`, has non-zero differential at `x`. -/
theorem mfderiv_comp_ne_zero_of_isLocalDiffeomorphAt {n : WithTop ℕ∞} (hn : n ≠ 0) {p : M → M'}
    {x : M} (hp : IsLocalDiffeomorphAt I I' n p x) {f : M' → ℝ}
    (hf : MDifferentiableAt I' 𝓘(ℝ, ℝ) f (p x)) (h : mfderiv I' 𝓘(ℝ, ℝ) f (p x) ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) (f ∘ p) x ≠ 0 := by
  rw [mfderiv_comp x hf (hp.mdifferentiableAt hn)]
  intro h0
  refine h (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := (hp.mfderivToContinuousLinearEquiv hn).surjective v
  exact congrArg (fun L => L u) h0

end Manifold

namespace Surface

variable {M F : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] [TopologicalSpace F] [T2Space F] [SigmaCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [BoundarylessManifold (𝓡∂ 2) F]

omit [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- **A sublevel set at a regular value has finitely many components.**  Let `p : F → M` be a
surjective local diffeomorphism of surfaces without boundary under which preimages of compact
sets are compact, with `F` oriented, and let `c` be a regular value of a smooth function `f` on
`M` with compact sublevel sets.  Then the complement, in the sublevel set `f ≤ c`, of each of
its connected components is compact. -/
theorem isCompact_preimage_Iic_diff_connectedComponentIn (o : Manifold.Orientation (𝓡∂ 2) F)
    {p : F → M} (hp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ p)
    (hpl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ p) (hps : Surjective p)
    (hpp : ∀ K, IsCompact K → IsCompact (p ⁻¹' K)) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hproper : ∀ a, IsCompact (f ⁻¹' Iic a)) {c : ℝ}
    (hc : ∀ x, f x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0) (x : M) :
    IsCompact (f ⁻¹' Iic c \ connectedComponentIn (f ⁻¹' Iic c) x) := by
  -- the sublevel set of `f ∘ p` is a bordism
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (f ∘ p) := hf.comp hp
  have hgproper : ∀ a, IsCompact ((f ∘ p) ⁻¹' Iic a) := fun a => hpp _ (hproper a)
  have hgc : ∀ y, (f ∘ p) y = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ p) y ≠ 0 := fun y hy =>
    Manifold.mfderiv_comp_ne_zero_of_isLocalDiffeomorphAt (by simp) (hpl y)
      (hf.mdifferentiableAt (by simp)) (hc (p y) hy)
  obtain ⟨D⟩ := nonempty_levelCollar o hg hgproper hgc
  obtain ⟨W, j, hj, -, hjr⟩ := D.exists_bordism_preimage_Iic hg.continuous (hgproper c)
  -- its image under `p` is the sublevel set of `f`
  have hr : range (p ∘ j) = f ⁻¹' Iic c := by
    rw [range_comp, hjr, preimage_comp, image_preimage_eq _ hps]
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) W.carrier
  have : Finite (ConnectedComponents W.carrier) := finite_of_compact_of_discrete
  have := isCompact_range_diff_connectedComponentIn (hp.continuous.comp hj.continuous) x
  rwa [hr] at this

/-- **A connected sublevel set around a compact set.**  Let `M` be a connected surface without
boundary, onto which an oriented surface `F` is mapped by a local diffeomorphism `p` under which
preimages of compact sets are compact.  For every compact subset `K` of `M` there are a smooth
real function `f` on `M` with compact sublevel sets and a regular value `c` of `f` such that
`f < c` on `K` and the sublevel set `f ≤ c` is connected. -/
theorem exists_connected_sublevel [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 2) F)
    {p : F → M} (hp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ p)
    (hpl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ p) (hps : Surjective p)
    (hpp : ∀ K, IsCompact K → IsCompact (p ⁻¹' K)) {K : Set M} (hK : IsCompact K) :
    ∃ (f : M → ℝ) (c : ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ a, IsCompact (f ⁻¹' Iic a)) ∧
      (∀ x, f x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0) ∧ K ⊆ f ⁻¹' Iio c ∧
      IsConnected (f ⁻¹' Iic c) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 2) M
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M
  -- a proper function, and a connected set around `K` on which it is bounded
  obtain ⟨f₀, hf₀, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := M)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨S, hS, hKS, b, hb⟩ := hK.exists_isConnected_superset_bddAbove hf₀.continuous
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  obtain ⟨c, hbc, hc⟩ := hreg b
  have hSc : ∀ x ∈ S, f₀ x < c := fun x hx => (hb (mem_image_of_mem f₀ hx)).trans_lt hbc
  -- the component `X'` of the sublevel set that contains it, and the rest `Y`
  set X : Set M := f₀ ⁻¹' Iic c with hX
  set X' : Set M := connectedComponentIn X x₀ with hX'
  have hXc : IsClosed X := isClosed_Iic.preimage hf₀.continuous
  have hSX' : S ⊆ X' := hS.isPreconnected.subset_connectedComponentIn hx₀ fun x hx => (hSc x hx).le
  have hX'X : X' ⊆ X := connectedComponentIn_subset X x₀
  have hX'c : IsClosed X' := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (hSX' hx₀)) (closure_minimal hX'X hXc))
  have hY : IsCompact (X \ X') :=
    isCompact_preimage_Iic_diff_connectedComponentIn o hp hpl hps hpp hf₀ hproper hc x₀
  -- a function which is `0` near `X'` and `1` on `Y`
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
    hX'c hY.isClosed (disjoint_sdiff_right)
  obtain ⟨U, hUo, hX'U, hUψ⟩ := mem_nhdsSet_iff_exists.1 hψ0
  have hψY : ∀ x ∈ X \ X', ψ x = 1 := fun x hx => hψ1.self_of_nhdsSet x hx
  -- raise the function on `Y`
  obtain ⟨m, hm⟩ := (hY.image hf₀.continuous).bddBelow
  set C : ℝ := max 0 (c - m) + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have hCm : c < m + C := by
    have := le_max_right 0 (c - m)
    linarith
  have hle : ∀ x, f₀ x ≤ f₀ x + C * ψ x := fun x =>
    le_add_of_nonneg_right (mul_nonneg hC0 (hψ x).1)
  have hsub : (fun x => f₀ x + C * ψ x) ⁻¹' Iic c = X' := by
    ext x
    constructor
    · intro hx
      have hxX : x ∈ X := (hle x).trans hx
      by_contra hxX'
      have h1 : m ≤ f₀ x := hm (mem_image_of_mem f₀ ⟨hxX, hxX'⟩)
      have h2 : f₀ x + C * ψ x ≤ c := hx
      rw [hψY x ⟨hxX, hxX'⟩, mul_one] at h2
      linarith
    · intro hx
      show f₀ x + C * ψ x ≤ c
      rw [show ψ x = 0 from hUψ (hX'U hx), mul_zero, add_zero]
      exact hX'X hx
  refine ⟨fun x => f₀ x + C * ψ x, c, hf₀.add (contMDiff_const.mul ψ.contMDiff), fun a => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact (hproper a).of_isClosed_subset
      (isClosed_Iic.preimage (hf₀.add (contMDiff_const.mul ψ.contMDiff)).continuous)
      fun x hx => (hle x).trans hx
  · -- near `X'` the function is `f₀`
    have hxX' : x ∈ X' := by
      rw [← hsub]
      exact le_of_eq hx
    have hev : (fun y => f₀ y + C * ψ y) =ᶠ[𝓝 x] f₀ := by
      filter_upwards [hUo.mem_nhds (hX'U hxX')] with y hy
      rw [show ψ y = 0 from hUψ hy, mul_zero, add_zero]
    rw [hev.mfderiv_eq]
    have hx' : f₀ x + C * ψ x = c := hx
    rw [show ψ x = 0 from hUψ (hX'U hxX'), mul_zero, add_zero] at hx'
    exact hc x hx'
  · show f₀ x + C * ψ x < c
    rw [show ψ x = 0 from hUψ (hX'U (hSX' (hKS hx))), mul_zero, add_zero]
    exact hSc x (hKS hx)
  · rw [hsub]
    exact isConnected_connectedComponentIn_iff.2 (hSc x₀ hx₀).le

end Surface
