import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Surgery on a framed link is a Dehn surgery

A gluing for surgery on a framed link cuts, along the tori of radius one, into the exterior of
the closed unit tubes and closed solid tori whose meridians are the longitudes of the tubes.

## Main results

* `Canon.IsFramedSurgeryGluing.isLinkSurgery`
-/

noncomputable section

open Topology Set Metric Function
open scoped Manifold ContDiff

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {ι : Type*} [Finite ι] {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The closed unit tube inside an open one. -/
def closedUnitTube (T : Circle × ℂ → M) (p : SolidTorus) : M := T (p.1, p.2)

namespace IsFramedSurgeryGluing

omit [Finite ι] in
/-- A point of a punctured old tube lies off every old core. -/
theorem tube_notMem_cores (g : IsFramedSurgeryGluing o o' τ σ ψ) (i : ι) {p : Circle × ℂ}
    (hp : p.2 ≠ 0) : τ i p ∈ (⋃ k, coreCircle (τ k))ᶜ := fun hc => by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hc
  exact g.notMem_core i k hp hk

omit [Finite ι] in
/-- The new tubes are embedded disjointly. -/
theorem newTube_injective (g : IsFramedSurgeryGluing o o' τ σ ψ) {i k : ι} {p q : Circle × ℂ}
    (e : σ i p = σ k q) : i = k ∧ p = q := by
  have hcore : ∀ {i : ι} {p : Circle × ℂ}, p.2 = 0 → σ i p ∈ ⋃ k, coreCircle (σ k) :=
    fun {i p} hp => mem_iUnion.2 ⟨i, p.1, by
      show σ i (p.1, 0) = _
      rw [← hp]⟩
  have hoff : ∀ {i : ι} {p : Circle × ℂ}, p.2 ≠ 0 → σ i p ∈ (⋃ k, coreCircle (σ k))ᶜ :=
    fun {i p} hp => by
      rw [g.newTube_eq i hp, ← g.image_compl]
      exact mem_image_of_mem ψ (g.tube_notMem_cores i (exchangeCircles_snd_ne_zero hp))
  have hik : i = k := by
    by_contra hne
    by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
    · exact Set.disjoint_left.1 (g.newTube_disjoint hne) ⟨p.1, by
        show σ i (p.1, 0) = _
        rw [← hp]⟩ ⟨q.1, by
        show σ k (q.1, 0) = _
        rw [← hq]; exact e.symm⟩
    · exact hoff hq (e ▸ hcore hp)
    · exact hoff hp (e.symm ▸ hcore hq)
    · rw [g.newTube_eq i hp, g.newTube_eq k hq] at e
      exact Set.disjoint_left.1 (g.link.disjoint hne) ⟨_, rfl⟩ ⟨_, (g.injOn
        (g.tube_notMem_cores i (exchangeCircles_snd_ne_zero hp))
        (g.tube_notMem_cores k (exchangeCircles_snd_ne_zero hq)) e).symm⟩
  exact ⟨hik, (g.newTube_isOpenEmbedding k).injective (by rw [← e, hik])⟩

/-- Surgery on a framed link is Dehn surgery on its closed unit tubes along their longitudes. -/
theorem isLinkSurgery [T2Space M] [CompactSpace M] [T2Space N]
    (g : IsFramedSurgeryGluing o o' τ σ ψ) :
    IsLinkSurgery (fun i => closedUnitTube (τ i))
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) N := by
  let T : ι → SolidTorus → M := fun i => closedUnitTube (τ i)
  have hT : IsTubeFamily T :=
    ⟨fun i => ⟨τ i, (g.link.tube i).isOpenEmbedding, fun _ => rfl⟩, fun i k hik =>
      (g.link.disjoint hik).mono (range_comp_subset_range (fun p : SolidTorus => (p.1, (p.2 : ℂ)))
        (τ i))
        (range_comp_subset_range (fun p : SolidTorus => (p.1, (p.2 : ℂ))) (τ k))⟩
  have himg : ∀ i, T i '' SolidTorus.openPart = τ i '' (univ ×ˢ ball 0 1) := fun i => by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hp)⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, ball_subset_closedBall hp⟩), (mem_ball_zero_iff.1 hp : ‖p.2‖ < 1), rfl⟩
  have hout : tubeExterior T ⊆ (⋃ k, coreCircle (τ k))ᶜ := fun q hq hc => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hc
    exact hq (mem_iUnion.2 ⟨i, by rw [himg]; exact ⟨(z, 0), ⟨mem_univ _, by simp⟩, rfl⟩⟩)
  have hclosed : IsClosed (tubeExterior T) := by
    refine (isOpen_iUnion fun i => ?_).isClosed_compl
    rw [himg]
    exact (g.link.tube i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have : CompactSpace (tubeExterior T) := isCompact_iff_compactSpace.1 hclosed.isCompact
  let j : tubeExterior T → N := fun q => ψ q
  let f : ι → SolidTorus → N := fun i p => σ i (p.1, p.2)
  have hb : ∀ a b : Circle, exchangeCircles (a, (b : ℂ)) = (b, (a : ℂ)) := fun a b => by
    refine Prod.ext (Circle.ext ?_) ?_
    · simp only [exchangeCircles]
      rw [Circle.coe_exp]
      simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (b : ℂ)
    · simp [exchangeCircles, Circle.norm_coe]
  have hf : ∀ i (a b : Circle), f i (SolidTorus.boundaryMap (a, b)) = ψ (τ i (b, a)) :=
    fun i a b => by
      show σ i (a, (b : ℂ)) = _
      rw [g.newTube_eq i (Circle.coe_ne_zero b), hb]
  refine ⟨hT, j, f,
    { isEmbedding := fun i => ?_
      isClosedEmbedding := ?_
      isClosedEmbedding_solidTorus := fun i => ?_
      disjoint := fun i k hik => Set.disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
        hik (g.newTube_injective (hp.trans hq.symm)).1
      union_eq_univ := ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }⟩
  · refine (Continuous.isClosedEmbedding ?_ fun p q e => ?_).isEmbedding
    · exact ((hT.isTube i).isEmbedding.continuous.comp
        SolidTorus.continuous_boundaryMap).subtype_mk _
    · exact SolidTorus.boundaryMap_injective
        ((hT.isTube i).isEmbedding.injective (congrArg Subtype.val e))
  · refine Continuous.isClosedEmbedding ?_ fun p q e =>
      Subtype.ext (g.injOn (hout p.2) (hout q.2) e)
    exact g.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val fun q => hout q.2
  · refine Continuous.isClosedEmbedding
      ((g.newTube_isOpenEmbedding i).continuous.comp (by fun_prop)) fun p q e => ?_
    obtain ⟨-, h⟩ := g.newTube_injective (i := i) (k := i) e
    exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ⋃ k, coreCircle (σ k)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨i, (z, ⟨0, by simp⟩), rfl⟩)
    · obtain ⟨q, hq, rfl⟩ : x ∈ ψ '' (⋃ k, coreCircle (τ k))ᶜ := by rw [g.image_compl]; exact hx
      by_cases hqx : q ∈ tubeExterior T
      · exact .inl ⟨⟨q, hqx⟩, rfl⟩
      · simp only [tubeExterior, mem_compl_iff, not_not, mem_iUnion] at hqx
        obtain ⟨i, ⟨b, z⟩, hz, rfl⟩ := hqx
        have hz0 : (z : ℂ) ≠ 0 := fun h0 => hq (mem_iUnion.2 ⟨i, b, by
          show τ i (b, 0) = τ i (b, z)
          rw [h0]⟩)
        have hn : ‖(exchangeCircles (b, (z : ℂ))).2‖ ≤ 1 := by
          simp only [exchangeCircles]
          simpa [Circle.norm_coe] using le_of_lt (show ‖(z : ℂ)‖ < 1 from hz)
        refine .inr (mem_iUnion.2 ⟨i, ((exchangeCircles (b, (z : ℂ))).1,
          ⟨_, mem_closedBall_zero_iff.2 hn⟩), ?_⟩)
        show σ i (exchangeCircles (b, (z : ℂ))) = ψ (τ i (b, z))
        rw [g.newTube_eq i (exchangeCircles_snd_ne_zero (p := (b, (z : ℂ))) hz0),
          exchangeCircles_exchangeCircles (p := (b, (z : ℂ))) hz0]
  · ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, ⟨a, z⟩, e⟩
      have hz0 : (z : ℂ) ≠ 0 := fun h0 => by
        have hm : ψ q ∈ (⋃ k, coreCircle (σ k))ᶜ := g.image_compl ▸ mem_image_of_mem ψ (hout q.2)
        exact hm (mem_iUnion.2 ⟨i, a, by simpa [f, j, h0] using e⟩)
      have hq : τ i (exchangeCircles (a, (z : ℂ))) = q := g.injOn
        (g.tube_notMem_cores i (exchangeCircles_snd_ne_zero (p := (a, (z : ℂ))) hz0)) (hout q.2)
        ((g.newTube_eq i (q := (a, (z : ℂ))) hz0).symm.trans e)
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hlt | h1
      · refine absurd ?_ q.2
        simp only [tubeExterior, mem_iUnion]
        refine ⟨i, ?_⟩
        rw [himg]
        exact ⟨_, ⟨mem_univ _, by simpa [exchangeCircles, Circle.norm_coe] using hlt⟩, hq⟩
      · refine ⟨SolidTorus.boundaryMap (a, ⟨z, mem_sphere_zero_iff_norm.2 h1⟩),
          ⟨_, rfl⟩, ?_⟩
        exact e
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact ⟨⟨hT.boundaryTorus i (b, a), (hf i a b).symm⟩, _, rfl⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨b, a⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(a, b), rfl⟩, hf i a b⟩
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(b, a), rfl⟩, (hf i a b).symm⟩
  · refine Slope.ofCoprime_isRepresentedBy _ ?_
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_image, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨⟨c, d⟩, hc, e⟩
      rw [hf] at e
      have := (g.link.tube i).isOpenEmbedding.injective (g.injOn
        (g.tube_notMem_cores i (p := (d, (c : ℂ))) (Circle.coe_ne_zero c))
        (g.tube_notMem_cores i (p := (a, (b : ℂ))) (Circle.coe_ne_zero b)) e)
      simp only [SolidTorus.meridian, mem_ofPred_eq] at hc
      subst hc
      simp only [Prod.mk.injEq] at this
      refine ⟨a, Prod.ext (by simp [torusCurve]) ?_⟩
      simpa [torusCurve] using Circle.ext this.2
    · rintro ⟨u, hu⟩
      simp [torusCurve] at hu
      exact ⟨(1, a), rfl, by rw [hf, ← hu.2]; rfl⟩

end IsFramedSurgeryGluing

end Canon
