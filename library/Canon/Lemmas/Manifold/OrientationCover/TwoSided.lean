/-
Level circles on a double cover are not preserved by the deck involution.
-/
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists
import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.Topology.AnnulusInvolution

/-!
# Level circles on a double cover are two-sided

Let `M` be an oriented surface with a continuous involution `τ` without fixed points, and let `F`
be a real function on `M` with `F ∘ τ = F` whose level `F = c` is bicollared
(`Surface.LevelCollar`), for instance a regular level of a proper smooth function.  The level set
is a disjoint union of circles, permuted by `τ`.

Suppose that `M` is an orientation double cover with deck involution `τ`, in the following
sense (hypothesis `hcov` below): a connected open set `A` of `M` which has a continuous map to
the plane whose fibres in `A` are the orbits of `τ` does not meet `τ A`.  For the orientation
double cover of a surface this is
`Manifold.TwistedIBundle.Cover.disjoint_image_deck_of_injective_plane`.
Then `τ` maps no circle of the level set to itself.  Indeed the collar of such a circle would be
an annulus preserved by `τ`, on which `τ` preserves the circles of constant `F`; by
`Circle.exists_continuousOn_eq_iff_of_annulus` the annulus has a map to the plane whose fibres
are the orbits of `τ`, and the annulus, being connected, does not meet its image under `τ`.

Hence the circles of the level set fall into pairs exchanged by `τ`: the level set is the
disjoint union of a closed set `Λ` and of `τ Λ`, and there is a smooth function `φ` with
`φ ∘ τ = -φ` which is `1` near `Λ` and `-1` near `τ Λ`.

## Main results

* `Surface.LevelCollar.apply_ne_of_mem_connectedComponent`: `τ` maps no point of a circle of
  the level set to a point of the same circle.
* `Surface.LevelCollar.exists_isClosed_disjoint_image`: the level set is the disjoint union of
  a closed set and of its image under `τ`.
* `Surface.LevelCollar.apply_notMem_connectedComponentIn`: `τ x` is not in the connected
  component of `x` in the level set.
* `Surface.LevelCollar.exists_contMDiff_antiInvariant`,
  `Surface.LevelCollar.exists_contMDiff_antiInvariant_band`,
  `Surface.exists_contMDiff_antiInvariant_of_regular`: a smooth function `φ` with `φ ∘ τ = -φ`
  which takes only the values `1` and `-1` near the level set, respectively on a band
  `|F - c| ≤ η`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

namespace LevelCollar

variable {o : Manifold.Orientation (𝓡∂ 2) M} {F : M → ℝ} {c : ℝ} (D : LevelCollar o F c)

/-- The bicollar is continuous on the region `|s| < δ`. -/
theorem continuousOn_β : ContinuousOn D.β {p | |p.1| < D.δ} :=
  fun _ hp => (D.continuousAt_β hp).continuousWithinAt

/-- The bicollar maps open subsets of the region `|s| < δ` to open sets. -/
theorem isOpen_image {U : Set (ℝ × D.L.carrier)} (hU : IsOpen U)
    (hUδ : U ⊆ {p | |p.1| < D.δ}) : IsOpen (D.β '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  exact D.image_mem_nhds (hUδ hp) (hU.mem_nhds hp)

/-- The zero section of the bicollar is continuous. -/
theorem continuous_β_zero : Continuous fun y : D.L.carrier => D.β (0, y) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h0 : |((0 : ℝ), y).1| < D.δ := by
    rw [abs_zero]
    exact D.δ_pos
  exact (D.continuousAt_β h0).comp (Continuous.prodMk_right (0 : ℝ)).continuousAt

/-- The zero section of the bicollar is injective. -/
theorem injective_β_zero : Function.Injective fun y : D.L.carrier => D.β (0, y) := by
  intro y y' h
  have h0 : ∀ y : D.L.carrier, ((0 : ℝ), y) ∈ {p : ℝ × D.L.carrier | |p.1| < D.δ} := by
    intro y
    show |(0 : ℝ)| < D.δ
    rw [abs_zero]
    exact D.δ_pos
  exact (Prod.mk.inj (D.injOn_β (h0 y) (h0 y') h)).2

/-- The image of the zero section of the bicollar is the level set. -/
theorem range_β_zero : range (fun y : D.L.carrier => D.β (0, y)) = F ⁻¹' {c} := by
  ext x
  rw [mem_preimage, mem_singleton_iff, D.eq_iff_mem_image]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(0, y), rfl, rfl⟩
  · rintro ⟨⟨s, y⟩, hs, rfl⟩
    have hs0 : s = 0 := hs
    exact ⟨y, by rw [hs0]⟩

/-- The zero section of the bicollar is a closed embedding of the level manifold. -/
theorem isClosedEmbedding_β_zero [T2Space M] :
    Topology.IsClosedEmbedding fun y : D.L.carrier => D.β (0, y) :=
  D.continuous_β_zero.isClosedEmbedding D.injective_β_zero

include D in
/-- A neighbourhood of a bicollared level contains a band `|F - c| ≤ η`. -/
theorem exists_band_subset {V : Set M} (hV : IsOpen V) (hFV : F ⁻¹' {c} ⊆ V) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, |F x - c| ≤ η → x ∈ V := by
  have hΩo : IsOpen {p : ℝ × D.L.carrier | |p.1| < D.δ} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hn : IsOpen ({p : ℝ × D.L.carrier | |p.1| < D.δ} ∩ D.β ⁻¹' V) :=
    D.continuousOn_β.isOpen_inter_preimage hΩo hV
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set D.L.carrier) ⊆
      {p : ℝ × D.L.carrier | |p.1| < D.δ} ∩ D.β ⁻¹' V := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    have hs0 : s = 0 := hs
    subst hs0
    refine ⟨?_, hFV ?_⟩
    · show |(0 : ℝ)| < D.δ
      rw [abs_zero]
      exact D.δ_pos
    · rw [← D.range_β_zero]
      exact mem_range_self y
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hn hsub
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨min (ε / 2) (D.δ / 2), lt_min (half_pos hε) (half_pos D.δ_pos), fun x hx => ?_⟩
  have h1 : |F x - c| < D.δ :=
    lt_of_le_of_lt (hx.trans (min_le_right _ _)) (half_lt_self D.δ_pos)
  obtain ⟨p, hp, rfl⟩ := D.cover x h1
  have h2 : F (D.β p) - c = p.1 := by
    rw [D.f_β p hp]
    ring
  rw [h2] at hx
  have h3 : p ∈ u ×ˢ v := by
    refine ⟨hεu ?_, hv (mem_univ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hε)
  exact (huv h3).2

section Involution

variable {τ : M → M}

/-- **No circle of a level set on a double cover is preserved by the deck involution.**  Let `τ`
be a continuous involution without fixed points of the surface `M` which preserves the function
`F`, and suppose that every connected open set of `M` with a continuous map to the plane whose
fibres are the orbits of `τ` is disjoint from its image under `τ`.  Then `τ` maps no point of a
bicollared level of `F` to a point of the same component of the level manifold. -/
theorem apply_ne_of_mem_connectedComponent (hτ : Continuous τ) (hinv : ∀ x, τ (τ x) = x)
    (hfree : ∀ x, τ x ≠ x) (hF : ∀ x, F (τ x) = F x)
    (hcov : ∀ A : Set M, IsOpen A → IsPreconnected A →
      (∃ Φ : M → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
        ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A))
    {y y' : D.L.carrier} (hy : y' ∈ connectedComponent y) :
    τ (D.β (0, y)) ≠ D.β (0, y') := by
  intro hcontra
  obtain ⟨φ, hφ⟩ := BordismB.ClosedOrientedManifold.exists_isParam D.L (ConnectedComponents.mk y)
  have hrange : range φ = connectedComponent y := by
    rw [hφ.range_eq]
    exact connectedComponents_preimage_singleton
  have : LocallyConnectedSpace D.L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) D.L.carrier
  have hCc : IsClosed (connectedComponent y) := isClosed_connectedComponent
  have hφo : IsOpenMap φ := hφ.isLocalDiffeomorph.isOpenMap
  have hΩo : IsOpen {p : ℝ × Circle | |p.1| < D.δ} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have h0 : |(0 : ℝ)| < D.δ := by
    rw [abs_zero]
    exact D.δ_pos
  -- the collar of the circle, an annulus
  let B : ℝ × Circle → M := fun p => D.β (p.1, φ p.2)
  have hBc : ContinuousOn B {p | |p.1| < D.δ} := by
    intro p hp
    have h1 : ContinuousAt D.β (p.1, φ p.2) := D.continuousAt_β (p := (p.1, φ p.2)) hp
    have h2 : Continuous fun p : ℝ × Circle => (p.1, φ p.2) :=
      continuous_fst.prodMk (φ.continuous.comp continuous_snd)
    exact (h1.comp (f := fun p : ℝ × Circle => (p.1, φ p.2)) h2.continuousAt).continuousWithinAt
  have hBi : InjOn B {p | |p.1| < D.δ} := by
    intro p hp q hq h
    have h1 := D.injOn_β (show (p.1, φ p.2) ∈ {p : ℝ × D.L.carrier | |p.1| < D.δ} from hp)
      (show (q.1, φ q.2) ∈ {p : ℝ × D.L.carrier | |p.1| < D.δ} from hq) h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext h2 (hφ.injective h3)
  have hBo : ∀ p : ℝ × Circle, |p.1| < D.δ → ∀ N ∈ 𝓝 p, B '' N ∈ 𝓝 (B p) := by
    intro p hp N hN
    have h1 : IsOpenMap fun p : ℝ × Circle => (p.1, φ p.2) := IsOpenMap.id.prodMap hφo
    have h2 : (fun p : ℝ × Circle => (p.1, φ p.2)) '' N ∈ 𝓝 (p.1, φ p.2) :=
      h1.image_mem_nhds hN
    have h3 := D.image_mem_nhds (p := (p.1, φ p.2)) hp h2
    rwa [image_image] at h3
  set A : Set M := B '' {p | |p.1| < D.δ} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    exact hBo p hp _ (hΩo.mem_nhds hp)
  have hAc : IsPreconnected A := by
    have h1 : IsPreconnected {p : ℝ × Circle | |p.1| < D.δ} := by
      have h2 : {p : ℝ × Circle | |p.1| < D.δ} = Ioo (-D.δ) D.δ ×ˢ (univ : Set Circle) := by
        ext p
        simp [abs_lt]
      rw [h2]
      exact isPreconnected_Ioo.prod isPreconnected_univ
    exact h1.image B hBc
  -- the collar of the other circles
  set A' : Set M := D.β '' {p | |p.1| < D.δ ∧ p.2 ∉ connectedComponent y} with hA'
  have hA'o : IsOpen A' := by
    refine D.isOpen_image ?_ fun p hp => hp.1
    exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (hCc.isOpen_compl.preimage continuous_snd)
  have hdisj : Disjoint A A' := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, ⟨hq1, hq2⟩, hq⟩
    have h1 := D.injOn_β hq1 (show (p.1, φ p.2) ∈ {p : ℝ × D.L.carrier | |p.1| < D.δ} from hp) hq
    apply hq2
    rw [h1, ← hrange]
    exact mem_range_self _
  -- the annulus is preserved by the involution
  have hτA : τ '' A ⊆ A := by
    refine IsPreconnected.subset_left_of_subset_union hAo hA'o hdisj ?_ ?_
      (hAc.image τ hτ.continuousOn)
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have h1 : |F (τ (B p)) - c| < D.δ := by
        rw [hF, D.f_β (p.1, φ p.2) hp, add_sub_cancel_left]
        exact hp
      obtain ⟨q, hq, hqx⟩ := D.cover _ h1
      by_cases hqC : q.2 ∈ connectedComponent y
      · left
        rw [← hrange] at hqC
        obtain ⟨z, hz⟩ := hqC
        refine ⟨(q.1, z), hq, ?_⟩
        show D.β (q.1, φ z) = _
        rw [hz]
        exact hqx
      · right
        exact ⟨q, ⟨hq, hqC⟩, hqx⟩
    · have hy0 : y ∈ range φ := by
        rw [hrange]
        exact mem_connectedComponent
      have hy'0 : y' ∈ range φ := by
        rw [hrange]
        exact hy
      obtain ⟨z, hz⟩ := hy0
      obtain ⟨z', hz'⟩ := hy'0
      refine ⟨τ (B (0, z)), ⟨B (0, z), ⟨(0, z), h0, rfl⟩, rfl⟩, ⟨(0, z'), h0, ?_⟩⟩
      show D.β (0, φ z') = τ (D.β (0, φ z))
      rw [hz, hz', hcontra]
  have hBτ : ∀ p : ℝ × Circle, |p.1| < D.δ → ∃ z, τ (B p) = B (p.1, z) := by
    intro p hp
    obtain ⟨q, hq, hqx⟩ := hτA ⟨B p, ⟨p, hp, rfl⟩, rfl⟩
    have h1 : F (B q) = F (τ (B p)) := by rw [hqx]
    rw [hF, D.f_β (q.1, φ q.2) hq, D.f_β (p.1, φ p.2) hp] at h1
    have h2 : q.1 = p.1 := add_left_cancel h1
    refine ⟨q.2, ?_⟩
    rw [← hqx, ← h2]
  -- the quotient of the annulus embeds in the plane
  obtain ⟨Φ, hΦc, hΦ⟩ :=
    Circle.exists_continuousOn_eq_iff_of_annulus hτ hinv hfree hBc hBi hBo hBτ
  have hd : Disjoint A (τ '' A) := by
    refine hcov A hAo hAc ⟨fun x => Complex.orthonormalBasisOneI.repr (Φ x), ?_, ?_⟩
    · exact Complex.orthonormalBasisOneI.repr.continuous.comp_continuousOn hΦc
    · intro x hx x' hx'
      rw [Complex.orthonormalBasisOneI.repr.injective.eq_iff]
      exact hΦ x hx x' hx'
  have hx : B (0, 1) ∈ A := ⟨(0, 1), h0, rfl⟩
  exact Set.disjoint_left.1 hd (hτA ⟨_, hx, rfl⟩) ⟨_, hx, rfl⟩

include D in
/-- **The circles of a level set on a double cover come in pairs.**  Under the hypotheses of
`Surface.LevelCollar.apply_ne_of_mem_connectedComponent`, the level set is the disjoint union of
a closed set and of its image under the involution `τ`. -/
theorem exists_isClosed_disjoint_image [T2Space M] (hτ : Continuous τ)
    (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) (hF : ∀ x, F (τ x) = F x)
    (hcov : ∀ A : Set M, IsOpen A → IsPreconnected A →
      (∃ Φ : M → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
        ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A)) :
    ∃ Λ : Set M, IsClosed Λ ∧ Disjoint Λ (τ '' Λ) ∧ Λ ∪ τ '' Λ = F ⁻¹' {c} := by
  classical
  have : LocallyConnectedSpace D.L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) D.L.carrier
  set ι : D.L.carrier → M := fun y => D.β (0, y) with hι
  have hιe : Topology.IsClosedEmbedding ι := D.isClosedEmbedding_β_zero
  have hιr : range ι = F ⁻¹' {c} := D.range_β_zero
  have hιF : ∀ y, F (ι y) = c := fun y => by
    have : ι y ∈ F ⁻¹' {c} := hιr ▸ mem_range_self y
    exact this
  -- the involution of the level manifold
  have hex : ∀ y, ∃ y', ι y' = τ (ι y) := by
    intro y
    have h1 : τ (ι y) ∈ range ι := by
      rw [hιr]
      show F (τ (ι y)) = c
      rw [hF, hιF]
    exact h1
  choose σ hσ using hex
  have hσσ : ∀ y, σ (σ y) = y := fun y => hιe.injective (by rw [hσ, hσ, hinv])
  have hσc : Continuous σ := by
    rw [hιe.isEmbedding.continuous_iff]
    have h1 : ι ∘ σ = τ ∘ ι := funext hσ
    rw [h1]
    exact hτ.comp hιe.continuous
  -- the involution of the set of circles
  let t : ConnectedComponents D.L.carrier → ConnectedComponents D.L.carrier :=
    hσc.connectedComponentsMap
  have ht : ∀ y, t (ConnectedComponents.mk y) = ConnectedComponents.mk (σ y) := fun y => rfl
  have htt : ∀ a, t (t a) = a := by
    intro a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [ht, ht, hσσ]
  have htne : ∀ a, t a ≠ a := by
    intro a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [ht]
    intro h
    have h1 : σ y ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.1 h
    exact D.apply_ne_of_mem_connectedComponent hτ hinv hfree hF hcov h1 (hσ y).symm
  -- one circle of each pair
  let _ : LinearOrder (ConnectedComponents D.L.carrier) := IsWellOrder.linearOrder WellOrderingRel
  let X : Set (ConnectedComponents D.L.carrier) := {a | a < t a}
  have : DiscreteTopology (ConnectedComponents D.L.carrier) := inferInstance
  refine ⟨ι '' (ConnectedComponents.mk ⁻¹' X), ?_, ?_, ?_⟩
  · exact hιe.isClosedMap _ ((isClosed_discrete X).preimage ConnectedComponents.continuous_coe)
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨y', hy', rfl⟩, h⟩
    have h1 : y = σ y' := hιe.injective (by rw [hσ]; exact h.symm)
    have h2 : ConnectedComponents.mk y' < t (ConnectedComponents.mk y') := hy'
    have h3 : ConnectedComponents.mk y < t (ConnectedComponents.mk y) := hy
    rw [h1, ← ht, htt] at h3
    exact lt_asymm h2 h3
  · ext x
    constructor
    · rintro (⟨y, -, rfl⟩ | ⟨_, ⟨y, -, rfl⟩, rfl⟩)
      · exact hιF y
      · show F (τ (ι y)) = c
        rw [hF, hιF]
    · intro hx
      rw [← hιr] at hx
      obtain ⟨y, rfl⟩ := hx
      rcases lt_or_gt_of_ne (htne (ConnectedComponents.mk y)) with h | h
      · right
        refine ⟨ι (σ y), ⟨σ y, ?_, rfl⟩, by rw [hσ, hinv]⟩
        show ConnectedComponents.mk (σ y) < t (ConnectedComponents.mk (σ y))
        rw [← ht, htt]
        exact h
      · left
        exact ⟨y, h, rfl⟩

include D in
/-- Under the hypotheses of `Surface.LevelCollar.apply_ne_of_mem_connectedComponent`, the
involution `τ` maps no point of the level set into its connected component in the level set. -/
theorem apply_notMem_connectedComponentIn [T2Space M] (hτ : Continuous τ)
    (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) (hF : ∀ x, F (τ x) = F x)
    (hcov : ∀ A : Set M, IsOpen A → IsPreconnected A →
      (∃ Φ : M → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
        ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A))
    {x : M} (hx : F x = c) : τ x ∉ connectedComponentIn (F ⁻¹' {c}) x := by
  obtain ⟨Λ, hΛc, hΛd, hΛu⟩ := D.exists_isClosed_disjoint_image hτ hinv hfree hF hcov
  have himg : τ '' Λ = τ ⁻¹' Λ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      show τ (τ w) ∈ Λ
      rw [hinv]
      exact hw
    · intro hz
      exact ⟨τ z, hz, hinv z⟩
  have hτΛc : IsClosed (τ '' Λ) := himg ▸ hΛc.preimage hτ
  intro hmem
  have hxl : x ∈ F ⁻¹' {c} := hx
  have hpre : IsPreconnected (connectedComponentIn (F ⁻¹' {c}) x) :=
    isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (F ⁻¹' {c}) x ⊆ Λ ∪ τ '' Λ :=
    hΛu ▸ connectedComponentIn_subset _ _
  have hxmem : x ∈ connectedComponentIn (F ⁻¹' {c}) x := mem_connectedComponentIn hxl
  have hne : (connectedComponentIn (F ⁻¹' {c}) x ∩ (Λ ∩ τ '' Λ)).Nonempty := by
    refine isPreconnected_closed_iff.1 hpre Λ (τ '' Λ) hΛc hτΛc hsub ?_ ?_
    · rcases (hΛu ▸ hxl : x ∈ Λ ∪ τ '' Λ) with h | h
      · exact ⟨x, hxmem, h⟩
      · rw [himg] at h
        exact ⟨τ x, hmem, h⟩
    · rcases (hΛu ▸ hxl : x ∈ Λ ∪ τ '' Λ) with h | h
      · exact ⟨τ x, hmem, ⟨x, h, rfl⟩⟩
      · exact ⟨x, hxmem, h⟩
  obtain ⟨z, -, hz1, hz2⟩ := hne
  exact Set.disjoint_left.1 hΛd hz1 hz2

include D in
/-- **An odd function which is `±1` near a level set of a double cover.**  Let `τ` be a smooth
involution without fixed points of the surface `M` which preserves the function `F`, and suppose
that every connected open set of `M` with a continuous map to the plane whose fibres are the
orbits of `τ` is disjoint from its image under `τ`.  Then there is a smooth function `φ` with
`φ ∘ τ = -φ` which takes only the values `1` and `-1` near a bicollared level of `F`. -/
theorem exists_contMDiff_antiInvariant [T2Space M] [SigmaCompactSpace M]
    (hτ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ τ) (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x)
    (hF : ∀ x, F (τ x) = F x)
    (hcov : ∀ A : Set M, IsOpen A → IsPreconnected A →
      (∃ Φ : M → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
        ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A)) :
    ∃ φ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, φ (τ x) = -φ x) ∧
      ∀ᶠ x in 𝓝ˢ (F ⁻¹' {c}), φ x = 1 ∨ φ x = -1 := by
  have hτc : Continuous τ := hτ.continuous
  obtain ⟨Λ, hΛc, hΛd, hΛu⟩ := D.exists_isClosed_disjoint_image hτc hinv hfree hF hcov
  have himg : τ '' Λ = τ ⁻¹' Λ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      show τ (τ w) ∈ Λ
      rw [hinv]
      exact hw
    · intro hz
      exact ⟨τ z, hz, hinv z⟩
  have hτΛc : IsClosed (τ '' Λ) := himg ▸ hΛc.preimage hτc
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  obtain ⟨u, hu0, hu1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2)
    (n := (⊤ : ℕ∞)) hτΛc hΛc hΛd.symm
  have huc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u := u.contMDiff
  refine ⟨fun x => u x - u (τ x), huc.sub (huc.comp hτ), fun x => ?_, ?_⟩
  · show u (τ x) - u (τ (τ x)) = -(u x - u (τ x))
    rw [hinv]
    ring
  · rw [← hΛu, nhdsSet_union, eventually_sup]
    constructor
    · have h1 : Tendsto τ (𝓝ˢ Λ) (𝓝ˢ (τ '' Λ)) :=
        hτc.tendsto_nhdsSet fun x hx => ⟨x, hx, rfl⟩
      filter_upwards [hu1, h1.eventually hu0] with x hx1 hx0
      left
      rw [hx1, hx0, sub_zero]
    · have h1 : Tendsto τ (𝓝ˢ (τ '' Λ)) (𝓝ˢ Λ) := by
        refine hτc.tendsto_nhdsSet fun x hx => ?_
        rw [himg] at hx
        exact hx
      filter_upwards [hu0, h1.eventually hu1] with x hx0 hx1
      right
      rw [hx1, hx0, zero_sub]

include D in
/-- **An odd function which is `±1` on a band around a level set of a double cover.**  Under
the hypotheses of `Surface.LevelCollar.exists_contMDiff_antiInvariant`, there are a smooth
function `φ` with `φ ∘ τ = -φ` and a positive `η` such that `φ` takes only the values `1` and
`-1` on the band `|F - c| ≤ η`. -/
theorem exists_contMDiff_antiInvariant_band [T2Space M] [SigmaCompactSpace M]
    (hτ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ τ) (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x)
    (hF : ∀ x, F (τ x) = F x)
    (hcov : ∀ A : Set M, IsOpen A → IsPreconnected A →
      (∃ Φ : M → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
        ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A)) :
    ∃ (φ : M → ℝ) (η : ℝ), 0 < η ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, φ (τ x) = -φ x) ∧
      ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1 := by
  obtain ⟨φ, hφ, hodd, hev⟩ := D.exists_contMDiff_antiInvariant hτ hinv hfree hF hcov
  obtain ⟨V, hV, hFV, hVφ⟩ := eventually_nhdsSet_iff_exists.1 hev
  obtain ⟨η, hη, hηV⟩ := D.exists_band_subset hV hFV
  exact ⟨φ, η, hη, hφ, hodd, fun x hx => hVφ x (hηV x hx)⟩

end Involution

end LevelCollar

/-- **An odd function which is `±1` on a band around a regular level of a double cover.**  Let
`M` be an oriented surface without boundary, `τ` a smooth involution of `M` without fixed points
such that every connected open set of `M` with a continuous map to the plane whose fibres are
the orbits of `τ` is disjoint from its image under `τ`.  Let `F` be a smooth function on `M`
with `F ∘ τ = F` and compact sublevel sets, and `c` a regular value of `F`.  Then there are a
smooth function `φ` with `φ ∘ τ = -φ` and a positive `η` such that `φ` takes only the values `1`
and `-1` on the band `|F - c| ≤ η`. -/
theorem exists_contMDiff_antiInvariant_of_regular {M : Type} [TopologicalSpace M] [T2Space M]
    [SigmaCompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (o : Manifold.Orientation (𝓡∂ 2) M) {τ : M → M}
    (hτ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ τ) (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x)
    (hcov : ∀ A : Set M, IsOpen A → IsPreconnected A →
      (∃ Φ : M → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
        ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A))
    {F : M → ℝ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (hFτ : ∀ x, F (τ x) = F x)
    (hproper : ∀ a, IsCompact (F ⁻¹' Iic a)) {c : ℝ}
    (hc : ∀ x, F x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) :
    ∃ (φ : M → ℝ) (η : ℝ), 0 < η ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, φ (τ x) = -φ x) ∧
      ∀ x, |F x - c| ≤ η → φ x = 1 ∨ φ x = -1 := by
  obtain ⟨D⟩ := nonempty_levelCollar o hF hproper hc
  exact D.exists_contMDiff_antiInvariant_band hτ hinv hfree hFτ hcov

end Surface
