/-
Base points of a closed oriented manifold can be chosen anywhere.
-/
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Base points can be moved

Let `M` be a closed oriented manifold of dimension at least two and `A` a finite set of points of
`M`.  Off `A` there is a set with exactly one point in each component, and any two such sets
correspond under the end of an isotopy that fixes the points near `A`.  So the choice of base points
adds nothing to a surface with marked points.

## Main results

* `Supplements.exists_basepoints`: one point in each component, off a finite set.
* `Supplements.exists_isPush_image_basepoints`: two such sets correspond under a push.
* `Supplements.exists_diffeomorph_image_basepoints`: the same, with the properties of a push
  written out.
-/

open Set Function Filter Module Topology AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-! ### Pushes -/

section Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {U : Set M} {Φ : M ≃ₘ⟮I, I⟯ M}

/-- A push in `U` is the identity near every point outside `U`. -/
theorem eventually_eq_of_isPush [T2Space M] (h : IsPush o U Φ) {a : M} (ha : a ∉ U) :
    ∀ᶠ y in 𝓝 a, Φ y = y := by
  obtain ⟨ψ, -, -, -, -, h1, C, hC, hCU, hid⟩ := h
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun haC => ha (hCU haC)] with y hy
  rw [← h1, hid 1 y hy]

/-- A push is homotopic to the identity. -/
theorem homotopic_of_isPush (h : IsPush o U Φ) :
    (ContinuousMap.id M).Homotopic ⟨Φ, Φ.continuous⟩ := by
  obtain ⟨ψ, hψ, -, -, h0, h1, -⟩ := h
  exact ⟨⟨⟨fun p : unitInterval × M => ψ p.1 p.2, hψ.continuous.comp
    (continuous_subtype_val.prodMap continuous_id)⟩, fun m => h0 m, fun m => h1 m⟩⟩

/-- A push maps every component to itself. -/
theorem mem_connectedComponent_of_isPush (h : IsPush o U Φ) (m : M) :
    Φ m ∈ connectedComponent m := by
  obtain ⟨ψ, hψ, -, -, h0, h1, -⟩ := h
  have hc : Continuous fun t : ℝ => ψ t m :=
    hψ.continuous.comp (continuous_id.prodMk continuous_const)
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, h0 m⟩ ⟨1, h1 m⟩

/-- A push preserves every orientation. -/
theorem preserves_of_isPush [FiniteDimensional ℝ F] [IsManifold I ∞ M] (h : IsPush o U Φ)
    (o' : Manifold.Orientation I M) : o'.Preserves o' Φ := by
  obtain ⟨ψ, hψ, -, -, h0, h1, -⟩ := h
  have e : (ψ 1 : M → M) = Φ := funext h1
  exact e ▸ o'.preserves_of_diffeomorph_family ψ hψ (Diffeomorph.ext h0) 1

end Push

/-! ### Base points -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A non-empty open set of a manifold of positive dimension is infinite. -/
theorem infinite_of_isOpen (hn : 0 < n) {U : Set M} (hU : IsOpen U) {m : M} (hm : m ∈ U) :
    U.Infinite := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := (chartAt (EuclideanSpace ℝ (Fin n)) m).image_mem_nhds (mem_chart_source _ m)
    (hU.mem_nhds hm)
  exact (infinite_of_mem_nhds _ h).of_image _

/-- **Base points exist**: off a finite set there is a set with exactly one point in each component
of a manifold of positive dimension. -/
theorem exists_basepoints (hn : 0 < n) {A : Set M} (hA : A.Finite) :
    ∃ B : Set M, Disjoint A B ∧ ∀ m : M, ∃! p, p ∈ B ∧ p ∈ connectedComponent m := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have h : ∀ c : ConnectedComponents M, ∃ p : M, p ∉ A ∧ (p : ConnectedComponents M) = c := by
    intro c
    obtain ⟨m, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, hp, hpA⟩ := ((infinite_of_isOpen hn (isOpen_connectedComponent (x := m))
      mem_connectedComponent).sdiff hA).nonempty
    exact ⟨p, hpA, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hp).symm⟩
  choose p hpA hp using h
  refine ⟨range p, disjoint_right.2 (forall_mem_range.2 hpA), fun m => ⟨p m, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · exact ConnectedComponents.coe_eq_coe'.1 (hp m)
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact congrArg p ((hp c).symm.trans (ConnectedComponents.coe_eq_coe'.2 hc))

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M]

/-- **Base points can be moved.**  Two sets with exactly one point in each component of a closed
oriented manifold of dimension at least two, both off a finite set `A`, correspond under a push that
is supported off `A`. -/
theorem exists_isPush_image_basepoints (hn : 1 < n) (o : Manifold.Orientation (𝓡 n) M)
    {A B B' : Set M} (hA : A.Finite) (hAB : Disjoint A B) (hAB' : Disjoint A B')
    (hB : ∀ m : M, ∃! p, p ∈ B ∧ p ∈ connectedComponent m)
    (hB' : ∀ m : M, ∃! p, p ∈ B' ∧ p ∈ connectedComponent m) :
    ∃ Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, IsPush o Aᶜ Φ ∧ Φ '' B = B' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  choose t ht hu using hB'
  have hinj : ∀ {b c : M}, b ∈ B → c ∈ B → connectedComponent b = connectedComponent c → b = c :=
    fun {b c} hb hc h => (hB b).unique ⟨hb, mem_connectedComponent⟩
      ⟨hc, h ▸ mem_connectedComponent⟩
  have : Finite (ConnectedComponents M) := inferInstance
  have : Finite B := Finite.of_injective (fun b : B => (b : ConnectedComponents M)) fun b c h =>
    Subtype.ext (hinj b.2 c.2 (ConnectedComponents.coe_eq_coe.1 h))
  have hfin : 1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have hpush : ∀ b : B, ∃ Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M,
      IsPush o (connectedComponent (b : M) \ A) Φ ∧ Φ b = t b := fun b =>
    exists_isPush_apply_eq o (isOpen_connectedComponent.sdiff hA.isClosed)
      (isPreconnected_diff_finite (I := 𝓡 n) (one_lt_rank_of_one_lt_finrank hfin)
        isOpen_connectedComponent isPreconnected_connectedComponent
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hA)
      ⟨mem_connectedComponent, disjoint_right.1 hAB b.2⟩ ⟨(ht b).2, disjoint_right.1 hAB' (ht b).1⟩
  choose Φ hΦ hb using hpush
  obtain ⟨Ψ, hΨ, hΨΦ, -⟩ := exists_isPush_pieces hΦ fun b c hbc => disjoint_left.2
    fun m hm hm' => hbc (Subtype.ext (hinj b.2 c.2
      ((connectedComponent_eq hm.1).trans (connectedComponent_eq hm'.1).symm)))
  have himg : ∀ b (hbB : b ∈ B), Ψ b = t b := fun b hbB =>
    (hΨΦ ⟨b, hbB⟩ b ⟨mem_connectedComponent, disjoint_right.1 hAB hbB⟩).trans (hb ⟨b, hbB⟩)
  refine ⟨Ψ, hΨ.mono (iUnion_subset fun b m hm => hm.2), Subset.antisymm ?_ fun c hc => ?_⟩
  · rintro _ ⟨b, hbB, rfl⟩
    exact himg b hbB ▸ (ht b).1
  · obtain ⟨b, ⟨hbB, hbc⟩, -⟩ := hB c
    exact ⟨b, hbB, (himg b hbB).trans (hu b c ⟨hc, connectedComponent_eq hbc ▸
      mem_connectedComponent⟩).symm⟩

/-- **Base points can be moved**, with the properties of the diffeomorphism written out: it carries
`B` onto `B'`, is the identity near the points of `A`, preserves every orientation, maps every
component to itself, is homotopic to the identity and acts as the identity on real cohomology. -/
theorem exists_diffeomorph_image_basepoints (hn : 1 < n) (o : Manifold.Orientation (𝓡 n) M)
    {A B B' : Set M} (hA : A.Finite) (hAB : Disjoint A B) (hAB' : Disjoint A B')
    (hB : ∀ m : M, ∃! p, p ∈ B ∧ p ∈ connectedComponent m)
    (hB' : ∀ m : M, ∃! p, p ∈ B' ∧ p ∈ connectedComponent m) :
    ∃ Φ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, Φ '' B = B' ∧ (∀ a ∈ A, ∀ᶠ y in 𝓝 a, Φ y = y) ∧
      (∀ o' : Manifold.Orientation (𝓡 n) M, o'.Preserves o' Φ) ∧
      (∀ m, Φ m ∈ connectedComponent m) ∧
      (ContinuousMap.id M).Homotopic ⟨Φ, Φ.continuous⟩ ∧
      ∀ q, singularCohomologyB.map ℝ ℝ q ⟨Φ, Φ.continuous⟩ = LinearMap.id := by
  obtain ⟨Φ, hΦ, h⟩ := exists_isPush_image_basepoints hn o hA hAB hAB' hB hB'
  refine ⟨Φ, h, fun a ha => eventually_eq_of_isPush hΦ (not_not_intro ha), preserves_of_isPush hΦ,
    mem_connectedComponent_of_isPush hΦ, homotopic_of_isPush hΦ, fun q => ?_⟩
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ q (homotopic_of_isPush hΦ),
    singularCohomologyB.map_id]

end Supplements

end
