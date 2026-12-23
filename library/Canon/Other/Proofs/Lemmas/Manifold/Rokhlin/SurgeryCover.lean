import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.LoopOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Topology.FiniteComplementSimplyConnected

/-!
# A cover of a surgery by space, the solid tori and a ball

The complement of the link in space, the open solid tori and a ball about the added point cover a
surgery; the ball misses the solid tori and meets space in a punctured ball.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_solidTorusHomeomorph`
* `Canon.Link.IsSurgeryGluing.exists_pointBall`
-/

noncomputable section

open Module Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein.FrameParity (E3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

namespace Link.IsSurgeryGluing

variable (g : L.IsSurgeryGluing o τ ψ σ)

include g in
/-- A new open solid torus is a product of a circle and a disc. -/
theorem exists_solidTorusHomeomorph (i : Fin L.numComponents) :
    ∃ Φ : Circle × ↥(ball (0 : ℂ) 1) ≃ₜ ↥(solidTorus σ i),
      ∀ p, (Φ p).1 = onSolidTorus (σ i) (p.1, p.2.1) := by
  have hc : Continuous (onSolidTorus (σ i)) :=
    continuous_onSolidTorus (g.solid_periodic i) (g.continuous_solid i)
  have hcov : Surjective tubeCover := fun p => ⟨_, tubeCover_arg p.1 p.2⟩
  have ho : IsOpenMap (onSolidTorus (σ i)) := fun V hV => by
    rw [← image_preimage_eq V hcov, ← image_comp,
      show onSolidTorus (σ i) ∘ tubeCover = σ i from
        funext (onSolidTorus_tubeCover (g.solid_periodic i))]
    exact (IsLocalDiffeomorph.isLocalHomeomorph fun p => g.solid_localDiffeomorph i p).isOpenMap _
      (hV.preimage (continuous_iff_continuousAt.2 fun p => by
        unfold tubeCover
        fun_prop))
  let f : Circle × ↥(ball (0 : ℂ) 1) → M := fun p => onSolidTorus (σ i) (p.1, p.2.1)
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun p q e => by
      obtain ⟨-, ha, hz⟩ := g.onSolidTorus_injective e
      exact Prod.ext ha (Subtype.ext hz))
    (ho.comp (IsOpenMap.id.prodMap isOpen_ball.isOpenMap_subtype_val))
  have hrange : range f = solidTorus σ i := by
    ext x
    constructor
    · rintro ⟨⟨a, z⟩, rfl⟩
      exact ⟨_, ⟨trivial, z.2⟩, rfl⟩
    · rintro ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
      exact ⟨((tubeCover (t, z)).1, ⟨z, hz⟩), onSolidTorus_tubeCover (g.solid_periodic i) (t, z)⟩
  exact ⟨hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), fun p => rfl⟩

include g in
/-- A ball about the added point, with a field of frames, fills up the cover by space and the
solid tori without meeting the latter. -/
theorem exists_pointBall :
    ∃ W : Set M, IsOpen W ∧ (∀ j, Disjoint W (solidTorus σ j)) ∧ IsSimplyConnected W ∧
      IsSimplyConnected (range g.spatial ∩ W) ∧
      (∀ x, x ∈ range g.spatial ∨ x ∈ W ∨ ∃ j, x ∈ solidTorus σ j) ∧
      ∃ e : C(↥W, PositiveFrames o 3), ∀ y, PositiveFrames.foot o 3 (e y) = y.1 := by
  have := g.t2Space
  have hN : SphereThree.northPole ∈ L.sphereImageᶜ := fun ⟨x, _, hx⟩ =>
    toSphereThree_ne_northPole x hx
  set p := ψ SphereThree.northPole
  have hp : p ∉ range g.spatial := fun ⟨x, hx⟩ =>
    toSphereThree_ne_northPole x.1 (g.exterior_injective (L.complementMap x).2 hN hx)
  -- the closed solid tori are compact and miss the added point
  let K : Set M := ⋃ j, σ j '' (Icc 0 1 ×ˢ closedBall 0 1)
  have hK : IsClosed K := (isCompact_iUnion fun j =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (g.continuous_solid j)).isClosed
  have hsub : ∀ j, solidTorus σ j ⊆ K := fun j => by
    rintro _ ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    refine mem_iUnion.2 ⟨j, (Int.fract t, z),
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ball_subset_closedBall hz⟩, ?_⟩
    have h : Periodic (fun s => σ j (s, z)) 1 := fun s => g.solid_periodic j s z
    simpa [Int.self_sub_floor] using h.sub_int_mul_eq ⌊t⌋ (x := t)
  have hpK : p ∉ K := by
    simp only [K, mem_iUnion, not_exists]
    rintro j ⟨⟨t, z⟩, -, e⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact g.core_notMem j t ⟨_, hN, e.symm⟩
    · obtain ⟨r, u, hr, rfl⟩ := exists_polar hz
      rw [← unitPoint_arg u, g.gluing j t _ r hr] at e
      exact toSphereThree_ne_northPole _ (g.exterior_injective (fun ⟨x, hx, hxe⟩ => by
        rw [toSphereThree_injective hxe] at hx
        exact g.tubes.apply_notMem_image _
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)) hx) hN e)
  set c := chartAt E3 p
  have hsrc : p ∈ c.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (c.image_mem_nhds hsrc (inter_mem (c.open_source.mem_nhds hsrc) (hK.isOpen_compl.mem_nhds hpK)))
  have htarget : ball (c p) r ⊆ c.target := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hball hy
    exact c.map_source hz.1
  set φ : E3 → M := c.symm ∘ OpenPartialHomeomorph.univBall (c p) r with hφdef
  have hb : ∀ v, OpenPartialHomeomorph.univBall (c p) r v ∈ ball (c p) r := fun v =>
    OpenPartialHomeomorph.univBall_target (c p) hr ▸
      (OpenPartialHomeomorph.univBall (c p) r).map_source (by simp)
  have hφ : Topology.IsOpenEmbedding φ := by
    have hs : ((OpenPartialHomeomorph.univBall (c p) r).trans c.symm).source = univ :=
      eq_univ_of_forall fun v => ⟨by simp, htarget (hb v)⟩
    exact OpenPartialHomeomorph.isOpenEmbedding _ hs
  have hW : range φ = c.symm '' ball (c p) r := by
    rw [hφdef, range_comp, ← image_univ, ← OpenPartialHomeomorph.univBall_source (c p) r,
      OpenPartialHomeomorph.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hr]
  have h0 : φ 0 = p := by
    show c.symm _ = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, c.left_inv hsrc]
  have hWK : ∀ v, φ v ∉ K := fun v => by
    obtain ⟨z, hz, he⟩ := hball (hb v)
    show c.symm _ ∉ K
    rw [← he, c.left_inv hz.1]
    exact hz.2
  have hcov : ∀ x, x ∈ range g.spatial ∨ x = p ∨ ∃ j, x ∈ solidTorus σ j := fun x => by
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨j, t, rfl⟩
    · rcases eq_or_ne q SphereThree.northPole with rfl | hq'
      · exact Or.inr (Or.inl rfl)
      · have e := toSphereThree_ofSphereThree hq'
        exact Or.inl ⟨⟨ofSphereThree q, fun h => hq ⟨_, h, e⟩⟩, congrArg ψ e⟩
    · exact Or.inr (Or.inr ⟨j, _, ⟨trivial, mem_ball_self one_pos⟩, rfl⟩)
  have hinter : range g.spatial ∩ range φ = φ '' {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, v, rfl⟩
      exact ⟨v, fun h => hp (by rw [mem_singleton_iff] at h; rwa [h, h0] at hx), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, mem_range_self v⟩
      rcases hcov (φ v) with h | h | ⟨j, h⟩
      · exact h
      · exact absurd (hφ.injective (h.trans h0.symm)) hv
      · exact absurd (hsub j h) (hWK v)
  have hdim : 2 < finrank ℝ E3 := by simp
  obtain ⟨η, e, -, he, -⟩ := exists_field_of_localDiffeomorph (o := o) (g := c.symm)
    (D := ball (c p) r) isOpen_ball (convex_ball _ _).isPreconnected
    (fun y hy => DehnLemma.isLocalDiffeomorphAt_chartAt_symm p (htarget hy))
    fun x hx y hy h => by rw [c.symm.injOn (htarget hx) (htarget hy) h]
  refine ⟨range φ, hφ.isOpen_range, fun j => ?_, ?_, ?_, fun x => ?_,
    e.comp ⟨fun y => ⟨y.1, hW ▸ y.2⟩, by fun_prop⟩, fun y => he _⟩
  · exact disjoint_left.2 fun x ⟨v, hv⟩ hx => hWK v (hv ▸ hsub j hx)
  · rw [← image_univ, hφ.isEmbedding.isSimplyConnected_image, ← compl_empty]
    exact isSimplyConnected_compl_finite hdim finite_empty
  · rw [hinter, hφ.isEmbedding.isSimplyConnected_image]
    exact isSimplyConnected_compl_finite hdim (finite_singleton 0)
  · rcases hcov x with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨0, h0.trans h.symm⟩)
    · exact Or.inr (Or.inr h)

end Link.IsSurgeryGluing

end Canon

end
