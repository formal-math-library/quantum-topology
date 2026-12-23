import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A ball bounded by a disc and a disc in the boundary

Two embedded discs with common rim form a sphere. When this sphere bounds a ball and the second
disc lies in the boundary of the manifold, the ball is a product region, so the first disc is
boundary parallel: the ball is a solid cylinder with the first disc as bottom and the second as
the rest of its frontier.

## Main results

* `exists_homeomorph_cylinder_closedBall`: the solid cylinder is a ball.
* `nonempty_homeomorph_sphere_of_discs`: the two discs form a sphere.
* `isBoundaryParallel_range_of_boundsBall`: the disc is boundary parallel.
* `exists_boundsBall_of_isBoundaryParallel_range`: conversely, a boundary parallel disc bounds a
  ball with a disc in the boundary.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

/-- The closed unit disc in the plane. -/
abbrev planeDisc : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1

/-- The coordinates of space as those of the plane and a height. -/
def planeHeightEquiv : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun v := (!₂[v 1, v 2], v 0)
  invFun p := !₂[p.2, p.1 0, p.1 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv p := by
    refine Prod.ext ?_ (by simp)
    ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The solid cylinder is a closed ball, its bottom, side and top going to the sphere. -/
theorem exists_homeomorph_cylinder_closedBall :
    ∃ Θ : planeDisc × I ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ p, ‖(Θ p).1‖ = 1 ↔
        ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  set P : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 1 ×ˢ Icc 0 1
  set C := planeHeightEquiv ⁻¹' P with hC
  have hcv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    have : planeHeightEquiv (a • x + b • y) = a • planeHeightEquiv x + b • planeHeightEquiv y := by
      refine Prod.ext ?_ (by simp [planeHeightEquiv])
      ext i; fin_cases i <;> simp [planeHeightEquiv]
    show planeHeightEquiv (a • x + b • y) ∈ P
    rw [this]
    exact ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).prod (convex_Icc (0 : ℝ) 1))
      hx hy ha hb hab
  have hcl : IsClosed C :=
    (isClosed_closedBall.prod isClosed_Icc).preimage planeHeightEquiv.continuous
  have hne : (interior C).Nonempty := by
    rw [hC, ← planeHeightEquiv.preimage_interior, interior_prod_eq, interior_Icc]
    refine ⟨planeHeightEquiv.symm (0, 1 / 2), ?_⟩
    rw [mem_preimage, Homeomorph.apply_symm_apply]
    exact ⟨ball_subset_interior_closedBall (mem_ball_self one_pos), by norm_num⟩
  have hbd : Bornology.IsBounded C := by
    have : IsCompact C := planeHeightEquiv.isClosedEmbedding.isCompact_preimage
      ((isCompact_closedBall _ _).prod isCompact_Icc)
    exact this.isBounded
  obtain ⟨φ, hφ⟩ := exists_homeomorph_closedBall_of_convex hcv hcl hne hbd
  let ψ : planeDisc × I ≃ₜ C :=
    { toFun := fun p => ⟨planeHeightEquiv.symm (p.1.1, p.2.1), by
        rw [hC, mem_preimage, Homeomorph.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩⟩
      invFun := fun v => (⟨(planeHeightEquiv v.1).1, v.2.1⟩, ⟨(planeHeightEquiv v.1).2, v.2.2⟩)
      left_inv := fun p => by simp
      right_inv := fun v => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨ψ.trans φ, fun p => ?_⟩
  rw [Homeomorph.trans_apply, hφ]
  show _ ∈ frontier (planeHeightEquiv ⁻¹' P) ↔ _
  rw [← planeHeightEquiv.preimage_frontier, mem_preimage]
  show planeHeightEquiv (planeHeightEquiv.symm (p.1.1, p.2.1)) ∈ frontier P ↔ _
  rw [Homeomorph.apply_symm_apply, frontier_prod_eq, closure_closedBall, closure_Icc,
    frontier_closedBall _ one_ne_zero, frontier_Icc zero_le_one]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_sphere_zero_iff_norm]
  have h1 : (p.1.1) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := p.1.2
  have h2 : (p.2 : ℝ) ∈ Icc (0 : ℝ) 1 := p.2.2
  simp only [h1, h2, true_and, and_true]
  rw [← Icc.coe_eq_zero, ← Icc.coe_eq_one]
  tauto

variable {M : Type*} [TopologicalSpace M]

/-- An embedded disc has a parametrisation with any given parametrisation of its rim. -/
theorem exists_disc_with_rim {g : planeDisc → M} (hg : IsEmbedding g)
    {γ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hγ : IsEmbedding γ)
    (hrim : range γ = g '' {p | ‖p.1‖ = 1}) :
    ∃ g' : planeDisc → M, IsEmbedding g' ∧ range g' = range g ∧
      ∀ u, g' (inclusion sphere_subset_closedBall u) = γ u := by
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → planeDisc := inclusion sphere_subset_closedBall
  have hι : IsEmbedding ι := IsEmbedding.inclusion _
  have hιr : range ι = {p : planeDisc | ‖p.1‖ = 1} := by
    ext p
    exact ⟨fun ⟨u, hu⟩ => hu ▸ mem_sphere_zero_iff_norm.1 u.2,
      fun hp => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩⟩
  have hfr : range γ = range (g ∘ ι) := by
    rw [range_comp, hιr, hrim]
  let φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (hγ.toHomeomorph.trans (Homeomorph.setCongr hfr)).trans (hg.comp hι).toHomeomorph.symm
  have hφ : ∀ u, g (ι (φ u)) = γ u := fun u =>
    congrArg Subtype.val ((hg.comp hι).toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hfr (hγ.toHomeomorph u)))
  let r : planeDisc ≃ₜ planeDisc := (radialHomeomorph φ).subtype fun x => by simp
  refine ⟨g ∘ r, hg.comp r.isEmbedding, r.surjective.range_comp g, fun u => ?_⟩
  have h : r (ι u) = ι (φ u) := Subtype.ext (radialHomeomorph_coe φ u)
  show g (r (ι u)) = γ u
  rw [h, hφ]

/-- Two embedded discs with the same rim have parametrisations that agree on it. -/
theorem exists_disc_eq_on_rim {f g : planeDisc → M} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hrim : f '' {p | ‖p.1‖ = 1} = g '' {p | ‖p.1‖ = 1}) :
    ∃ g' : planeDisc → M, IsEmbedding g' ∧ range g' = range g ∧ ∀ p, ‖p.1‖ = 1 → g' p = f p := by
  have hr : range (f ∘ inclusion sphere_subset_closedBall) = g '' {p | ‖p.1‖ = 1} := by
    rw [range_comp, ← hrim]
    congr 1
    ext p
    exact ⟨fun ⟨u, hu⟩ => hu ▸ mem_sphere_zero_iff_norm.1 u.2,
      fun hp => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩⟩
  obtain ⟨g', hg', hgr, h⟩ := exists_disc_with_rim hg (hf.comp (IsEmbedding.inclusion _)) hr
  exact ⟨g', hg', hgr, fun p hp => h ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩⟩

/-- The bottom, side and top of the solid cylinder. -/
def cylinderFrontier : Set (planeDisc × I) :=
  {p | ‖p.1.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}

/-- Two discs that agree on their rims, and otherwise are disjoint, are the image of the frontier
of the cylinder, the first disc that of the bottom. -/
theorem exists_cylinderFrontier_map {f g' : planeDisc → M} (hf : IsEmbedding f)
    (hg' : IsEmbedding g')
    (hfg : ∀ p, ‖p.1‖ = 1 → g' p = f p) (hint : range f ∩ range g' ⊆ f '' {p | ‖p.1‖ = 1}) :
    ∃ θ : planeDisc × I → M, ContinuousOn θ cylinderFrontier ∧ InjOn θ cylinderFrontier ∧
      θ '' cylinderFrontier = range f ∪ range g' ∧ (∀ x, θ (x, 0) = f x) ∧
      ∀ p, ‖p.1.1‖ = 1 ∨ p.2 = 1 → θ p ∈ range g' := by
  -- the side and the top of the cylinder as a disc
  let ψ : planeDisc × I → planeDisc := fun p => ⟨(1 - (p.2 : ℝ) / 2) • p.1.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2.2])]
    have := mem_closedBall_zero_iff.1 p.1.2
    nlinarith [norm_nonneg p.1.1, p.2.2.1, p.2.2.2]⟩
  have hψn : ∀ p, ‖(ψ p).1‖ = (1 - (p.2 : ℝ) / 2) * ‖p.1.1‖ := fun p => by
    show ‖(1 - (p.2 : ℝ) / 2) • p.1.1‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2.2])]
  have hψc : Continuous ψ := by fun_prop
  have hψ0 : ∀ x, ψ (x, 0) = x := fun x => Subtype.ext (by simp [ψ])
  set R : Set (planeDisc × I) := cylinderFrontier with hR
  let θ : planeDisc × I → M := fun p => if p.2 = 0 then f p.1 else g' (ψ p)
  have hθ0 : ∀ x, θ (x, 0) = f x := fun x => if_pos rfl
  have hθ1 : ∀ p, ‖p.1.1‖ = 1 ∨ p.2 = 1 → θ p = g' (ψ p) := fun p hp => by
    by_cases h0 : p.2 = 0
    · obtain ⟨x, t⟩ := p
      dsimp only at h0
      subst h0
      rcases hp with h | h
      · rw [hθ0, hψ0, hfg x h]
      · exact absurd h zero_ne_one
    · exact if_neg h0
  have hθc : ContinuousOn θ R := by
    have hA : IsClosed {p : planeDisc × I | p.2 = 0} := isClosed_eq continuous_snd continuous_const
    have hB : IsClosed {p : planeDisc × I | ‖p.1.1‖ = 1 ∨ p.2 = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq continuous_snd continuous_const)
    have h1 : ContinuousOn θ {p | p.2 = 0} :=
      (hf.continuous.comp continuous_fst).continuousOn.congr fun p hp => if_pos hp
    have h2 : ContinuousOn θ {p | ‖p.1.1‖ = 1 ∨ p.2 = 1} :=
      (hg'.continuous.comp hψc).continuousOn.congr fun p hp => hθ1 p hp
    exact (h1.union_of_isClosed h2 hA hB).mono fun p hp => by
      rcases hp with h | h | h
      exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  have hθi : InjOn θ R := by
    have hmix : ∀ p q : planeDisc × I, p.2 = 0 → q ∈ R → q.2 ≠ 0 → θ p = θ q → False := by
      rintro ⟨x, _⟩ q rfl hq hq0 h
      have hq' : ‖q.1.1‖ = 1 ∨ q.2 = 1 := hq.imp_right fun h => h.resolve_left hq0
      rw [hθ0, hθ1 q hq'] at h
      obtain ⟨y, hy, hyx⟩ := hint ⟨mem_range_self x, h ▸ mem_range_self (ψ q)⟩
      have hxy : y = x := hf.injective hyx
      subst hxy
      rw [← hfg y hy] at h
      have hn := hψn q
      rw [← hg'.injective h, hy] at hn
      have hq1 := mem_closedBall_zero_iff.1 q.1.2
      have hq2 : 0 < (q.2 : ℝ) := unitInterval.pos_iff_ne_zero.2 hq0
      nlinarith [norm_nonneg q.1.1, q.2.2.2]
    intro p hp q hq h
    by_cases hp0 : p.2 = 0
    · by_cases hq0 : q.2 = 0
      · obtain ⟨x, s⟩ := p
        obtain ⟨y, t⟩ := q
        dsimp only at hp0 hq0
        subst hp0 hq0
        rw [hθ0, hθ0] at h
        rw [hf.injective h]
      · exact (hmix p q hp0 hq hq0 h).elim
    · by_cases hq0 : q.2 = 0
      · exact (hmix q p hq0 hp hp0 h.symm).elim
      have hp' : ‖p.1.1‖ = 1 ∨ p.2 = 1 := hp.imp_right fun h => h.resolve_left hp0
      have hq' : ‖q.1.1‖ = 1 ∨ q.2 = 1 := hq.imp_right fun h => h.resolve_left hq0
      rw [hθ1 p hp', hθ1 q hq'] at h
      have hpq : (1 - (p.2 : ℝ) / 2) • p.1.1 = (1 - (q.2 : ℝ) / 2) • q.1.1 :=
        congrArg Subtype.val (hg'.injective h)
      have hn := congrArg (fun v => ‖v‖) hpq
      simp only [norm_smul, Real.norm_eq_abs] at hn
      rw [abs_of_nonneg (by linarith [p.2.2.2]), abs_of_nonneg (by linarith [q.2.2.2])] at hn
      have h2 : p.2 = q.2 := by
        refine Subtype.ext ?_
        rcases hp' with h1 | h1 <;> rcases hq' with h3 | h3
        · rw [h1, h3] at hn; linarith
        · rw [h1, h3] at hn
          simp only [h3, Icc.coe_one]
          have := mem_closedBall_zero_iff.1 q.1.2
          have hp2 := p.2.2.2
          norm_num at hn; linarith
        · rw [h1, h3] at hn
          simp only [h1, Icc.coe_one]
          have := mem_closedBall_zero_iff.1 p.1.2
          have hq2 := q.2.2.2
          norm_num at hn; linarith
        · rw [h1, h3]
      rw [h2] at hpq
      exact Prod.ext (Subtype.ext (smul_right_injective _
        (show (1 - (q.2 : ℝ) / 2) ≠ 0 by linarith [q.2.2.2]) hpq)) h2
  have hθr : θ '' R = range f ∪ range g' := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      by_cases hp0 : p.2 = 0
      · exact .inl ⟨p.1, (if_pos hp0).symm⟩
      · exact .inr ⟨ψ p, (if_neg hp0).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), .inr (.inl rfl), hθ0 x⟩
    · rintro _ ⟨y, rfl⟩
      rcases le_or_gt ‖y.1‖ (1 / 2) with hy | hy
      · let x : planeDisc := ⟨(2 : ℝ) • y.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]; linarith⟩
        refine ⟨(x, 1), .inr (.inr rfl), (hθ1 (x, 1) (.inr rfl)).trans (congrArg g' ?_)⟩
        exact Subtype.ext (by simp [ψ, x, smul_smul]; norm_num)
      · have hy1 := mem_closedBall_zero_iff.1 y.2
        have hy0 : ‖y.1‖ ≠ 0 := (lt_trans (by norm_num) hy).ne'
        have hu : ‖‖y.1‖⁻¹ • y.1‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.1 hy0)
        let x : planeDisc := ⟨‖y.1‖⁻¹ • y.1, mem_closedBall_zero_iff.2 hu.le⟩
        let t : I := ⟨2 * (1 - ‖y.1‖), by constructor <;> linarith⟩
        refine ⟨(x, t), .inl hu, (hθ1 (x, t) (.inl hu)).trans (congrArg g' ?_)⟩
        refine Subtype.ext ?_
        show (1 - 2 * (1 - ‖y.1‖) / 2) • (‖y.1‖⁻¹ • y.1) = y.1
        rw [smul_smul, show 1 - 2 * (1 - ‖y.1‖) / 2 = ‖y.1‖ by ring, mul_inv_cancel₀ hy0, one_smul]
  exact ⟨θ, hθc, hθi, hθr, hθ0, fun p hp => hθ1 p hp ▸ mem_range_self _⟩

/-- An injection of the frontier of the cylinder onto the sphere of a ball extends to an
embedding of the cylinder onto the ball. -/
theorem exists_embedding_cylinder_of_ball [T2Space M] {θ : planeDisc × I → M}
    (hθc : ContinuousOn θ cylinderFrontier) (hθi : InjOn θ cylinderFrontier)
    {B : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hBe : IsEmbedding B)
    (hBs : B '' {p | ‖p.1‖ = 1} = θ '' cylinderFrontier) :
    ∃ H : planeDisc × I → M, IsEmbedding H ∧ range H = range B ∧
      ∀ p ∈ cylinderFrontier, H p = θ p := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  set R : Set (planeDisc × I) := cylinderFrontier with hR
  -- the frontier of the cylinder as the sphere of the ball
  let S₂ := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let ι : S₂ → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := inclusion sphere_subset_closedBall
  have hιs : ∀ u, ‖(ι u).1‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 u.2
  have hΘR : ∀ u, Θ.symm (ι u) ∈ R := fun u => (hΘ _).1 (by rw [Θ.apply_symm_apply]; exact hιs u)
  have hιB : range (B ∘ ι) = θ '' R := by
    rw [range_comp, ← hBs]
    congr 1
    ext p
    exact ⟨fun ⟨u, hu⟩ => hu ▸ hιs u, fun hp => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩⟩
  let a : S₂ → range (B ∘ ι) := fun u =>
    ⟨θ (Θ.symm (ι u)), hιB ▸ mem_image_of_mem θ (hΘR u)⟩
  have ha : Continuous a := (hθc.comp_continuous
    (Θ.symm.continuous.comp (continuous_inclusion _)) hΘR).subtype_mk _
  have haB : Function.Bijective a := by
    refine ⟨fun u v huv => inclusion_injective _ (Θ.symm.injective
      (hθi (hΘR u) (hΘR v) (congrArg Subtype.val huv))), fun z => ?_⟩
    obtain ⟨p, hp, hpz⟩ : (z : M) ∈ θ '' R := hιB ▸ z.2
    refine ⟨⟨(Θ p).1, mem_sphere_zero_iff_norm.2 ((hΘ p).2 hp)⟩, Subtype.ext ?_⟩
    show θ (Θ.symm (Θ p)) = z
    rw [Θ.symm_apply_apply, hpz]
  have : CompactSpace S₂ := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let φ : S₂ ≃ₜ S₂ := (ha.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a haB)).trans
    (hBe.comp (IsEmbedding.inclusion sphere_subset_closedBall)).toHomeomorph.symm
  have hφ : ∀ u, B (ι (φ u)) = θ (Θ.symm (ι u)) := fun u =>
    congrArg Subtype.val
      ((hBe.comp (IsEmbedding.inclusion sphere_subset_closedBall)).toHomeomorph.apply_symm_apply
        (a u))
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (radialHomeomorph φ).subtype fun x => by simp
  -- the product region
  refine ⟨B ∘ r ∘ Θ, hBe.comp (r.isEmbedding.comp Θ.isEmbedding),
    (r.surjective.comp Θ.surjective).range_comp B, fun p hp => ?_⟩
  let u : S₂ := ⟨(Θ p).1, mem_sphere_zero_iff_norm.2 ((hΘ p).2 hp)⟩
  have h1 : r (Θ p) = ι (φ u) := Subtype.ext (radialHomeomorph_coe φ u)
  show B (r (Θ p)) = θ p
  rw [h1, hφ u]
  exact congrArg θ (Θ.symm_apply_apply p)

/-- Two embedded discs with common rim that are otherwise disjoint form a sphere. -/
theorem nonempty_homeomorph_sphere_of_discs [T2Space M] {f g : planeDisc → M} (hf : IsEmbedding f)
    (hg : IsEmbedding g) (hrim : f '' {p | ‖p.1‖ = 1} = g '' {p | ‖p.1‖ = 1})
    (hint : range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1}) :
    Nonempty ((range f ∪ range g : Set M) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨g', hg', hgr, hfg⟩ := exists_disc_eq_on_rim hf hg hrim
  rw [← hgr] at hint ⊢
  obtain ⟨θ, hθc, hθi, hθr, -, -⟩ := exists_cylinderFrontier_map hf hg' hfg hint
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → planeDisc × I :=
    Θ.symm ∘ inclusion sphere_subset_closedBall
  have hu : ∀ x, u x ∈ cylinderFrontier := fun x => (hΘ _).1 (by
    simp only [u, Function.comp_apply, Θ.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 x.2)
  have hθu : IsEmbedding (θ ∘ u) := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact ((hθc.comp_continuous (Θ.symm.continuous.comp (continuous_inclusion _))
      hu).isClosedEmbedding
      fun a b h => inclusion_injective _ (Θ.symm.injective (hθi (hu a) (hu b) h))).isEmbedding
  have hr : range (θ ∘ u) = range f ∪ range g' := by
    rw [range_comp, ← hθr]
    congr 1
    ext p
    refine ⟨fun ⟨x, hx⟩ => hx ▸ hu x,
      fun hp => ⟨⟨(Θ p).1, mem_sphere_zero_iff_norm.2 ((hΘ p).2 hp)⟩, ?_⟩⟩
    exact Θ.symm_apply_apply p
  exact ⟨(hθu.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- An embedded disc which, with a disc in the boundary that has the same rim and is otherwise
disjoint from it, forms a sphere bounding a ball is boundary parallel. -/
theorem isBoundaryParallel_range_of_boundsBall [T2Space M] {f g : planeDisc → M}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (hrim : f '' {p | ‖p.1‖ = 1} = g '' {p | ‖p.1‖ = 1})
    (hint : range f ∩ range g ⊆ f '' {p | ‖p.1‖ = 1})
    (hgb : range g ⊆ manifoldBoundary 3 M) (hB : BoundsBall (range f ∪ range g)) :
    IsBoundaryParallel (range f) := by
  obtain ⟨g', hg', hgr, hfg⟩ := exists_disc_eq_on_rim hf hg hrim
  rw [← hgr] at hgb hB hint
  obtain ⟨θ, hθc, hθi, hθr, hθ0, hθ1⟩ := exists_cylinderFrontier_map hf hg' hfg hint
  obtain ⟨B, hBe, hBs⟩ := hB
  obtain ⟨H, hH, -, hHθ⟩ := exists_embedding_cylinder_of_ball hθc hθi hBe (hBs.trans hθr.symm)
  let e : planeDisc ≃ₜ range f := hf.toHomeomorph
  let h : range f × I → M := fun q => H (e.symm q.1, q.2)
  have hhe : IsEmbedding h := hH.comp (e.symm.isEmbedding.prodMap IsEmbedding.id)
  have : CompactSpace (range f) := isCompact_iff_compactSpace.1 (isCompact_range hf.continuous)
  refine ⟨h, hhe.continuous.isClosedEmbedding hhe.injective, fun x => ?_, fun x => ?_,
    fun x hx t => ?_⟩
  · show H (e.symm x, 0) = x
    rw [hHθ (e.symm x, 0) (Or.inr (Or.inl rfl)), hθ0]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · show H (e.symm x, 1) ∈ _
    rw [hHθ (e.symm x, 1) (Or.inr (Or.inr rfl))]
    exact hgb (hθ1 (e.symm x, 1) (Or.inr rfl))
  · have hn : ‖(e.symm x).1‖ = 1 := by
      rw [← mem_manifoldBoundary_closedBall_iff, ← image_manifoldBoundary (n := 2) e.symm]
      exact mem_image_of_mem _ hx
    show H (e.symm x, t) ∈ _
    rw [hHθ (e.symm x, t) (Or.inl hn)]
    exact hgb (hθ1 (e.symm x, t) (Or.inl hn))

/-- A boundary parallel disc and the disc that the side and top of its product region give in the
boundary have the same rim and bound a ball. -/
theorem exists_boundsBall_of_isBoundaryParallel_range {f : planeDisc → M} (hf : IsEmbedding f)
    (h : IsBoundaryParallel (range f)) :
    ∃ g : planeDisc → M, IsEmbedding g ∧ range g ⊆ manifoldBoundary 3 M ∧
      g '' {p | ‖p.1‖ = 1} = f '' {p | ‖p.1‖ = 1} ∧ BoundsBall (range f ∪ range g) := by
  obtain ⟨h', hh, h0, h1, hb⟩ := h
  let e : planeDisc ≃ₜ range f := hf.toHomeomorph
  let H : planeDisc × I → M := fun p => h' (e p.1, p.2)
  have hH : IsEmbedding H := hh.isEmbedding.comp (e.isEmbedding.prodMap IsEmbedding.id)
  have hm : ∀ x : planeDisc, 0 < max (1 / 2 : ℝ) ‖x.1‖ := fun x =>
    lt_max_of_lt_left one_half_pos
  -- the side and the top as a disc, and the projection back to the disc
  let K : planeDisc → planeDisc × I := fun x =>
    (⟨(max (1 / 2 : ℝ) ‖x.1‖)⁻¹ • x.1, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm x).le,
        inv_mul_le_iff₀ (hm x), mul_one]
      exact le_max_right _ _⟩, projIcc 0 1 zero_le_one (2 * (1 - ‖x.1‖)))
  let ψ : planeDisc × I → planeDisc := fun p => ⟨(1 - (p.2 : ℝ) / 2) • p.1.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2.2])]
    have := mem_closedBall_zero_iff.1 p.1.2
    nlinarith [norm_nonneg p.1.1, p.2.2.1, p.2.2.2]⟩
  have hKc : Continuous K :=
    ((((continuous_const.max (by fun_prop)).inv₀ fun x => (hm x).ne').smul
      continuous_subtype_val).subtype_mk _).prodMk (continuous_projIcc.comp (by fun_prop))
  have htop : ∀ x : planeDisc, ‖x.1‖ ≤ 1 / 2 → ((K x).2 : ℝ) = 1 := fun x hx => by
    simp [K, projIcc_of_right_le _ (show (1 : ℝ) ≤ 2 * (1 - ‖x.1‖) by linarith)]
  have hside : ∀ x : planeDisc, 1 / 2 ≤ ‖x.1‖ →
      ‖(K x).1.1‖ = 1 ∧ ((K x).2 : ℝ) = 2 * (1 - ‖x.1‖) := fun x hx => by
    have h2 : 2 * (1 - ‖x.1‖) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [mem_closedBall_zero_iff.1 x.2], by linarith⟩
    refine ⟨?_, by simp [K, projIcc_of_mem _ h2]⟩
    simp only [K, max_eq_right hx]
    exact norm_smul_inv_norm (norm_pos_iff.1 (by linarith))
  have hKψ : Function.LeftInverse ψ K := fun x => Subtype.ext <| by
    show (1 - ((K x).2 : ℝ) / 2) • ((max (1 / 2 : ℝ) ‖x.1‖)⁻¹ • x.1) = x.1
    have : 1 - ((K x).2 : ℝ) / 2 = max (1 / 2 : ℝ) ‖x.1‖ := by
      rcases le_total ‖x.1‖ (1 / 2) with hx | hx
      · rw [htop x hx, max_eq_left hx]; norm_num
      · rw [(hside x hx).2, max_eq_right hx]; ring
    rw [this, smul_inv_smul₀ (hm x).ne']
  have hK : ∀ p : planeDisc × I, ‖p.1.1‖ = 1 ∨ p.2 = 1 → K (ψ p) = p := fun p hp => by
    have hψ : ‖(ψ p).1‖ = (1 - (p.2 : ℝ) / 2) * ‖p.1.1‖ := by
      show ‖(1 - (p.2 : ℝ) / 2) • p.1.1‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by linarith [p.2.2.2])]
    have hmax : max (1 / 2 : ℝ) ‖(ψ p).1‖ = 1 - (p.2 : ℝ) / 2 := by
      rcases hp with hp | hp
      · rw [hψ, hp, mul_one, max_eq_right (by linarith [p.2.2.2])]
      · rw [hψ, hp, Icc.coe_one, max_eq_left]
        · norm_num
        · nlinarith [mem_closedBall_zero_iff.1 p.1.2]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (max (1 / 2 : ℝ) ‖(ψ p).1‖)⁻¹ • ((1 - (p.2 : ℝ) / 2) • p.1.1) = p.1.1
      rw [hmax, inv_smul_smul₀ (by linarith [p.2.2.2] : (1 - (p.2 : ℝ) / 2) ≠ 0)]
    · rcases hp with hp | hp
      · rw [(hside _ (by rw [hψ, hp]; linarith [p.2.2.2])).2, hψ, hp]; ring
      · rw [htop _ (by rw [hψ, hp, Icc.coe_one]; nlinarith [mem_closedBall_zero_iff.1 p.1.2]),
          hp, Icc.coe_one]
  refine ⟨H ∘ K, hH.comp (hKψ.isEmbedding (by fun_prop) hKc), ?_, image_congr fun x hx => ?_,
    ?_⟩
  · rintro _ ⟨x, rfl⟩
    rcases le_total ‖x.1‖ (1 / 2) with hx | hx
    · show h' (e (K x).1, (K x).2) ∈ _
      rw [show (K x).2 = 1 from Subtype.ext (htop x hx)]
      exact h1 _
    · refine hb _ ?_ _
      rw [← image_manifoldBoundary (n := 2) e]
      exact mem_image_of_mem e (mem_manifoldBoundary_closedBall_iff.2 (hside x hx).1)
  · have h := hside x (by rw [hx]; norm_num)
    have hx0 : K x = (x, 0) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (by rw [h.2, hx]; norm_num))
      show (max (1 / 2 : ℝ) ‖x.1‖)⁻¹ • x.1 = x.1
      rw [hx, max_eq_right (by norm_num), inv_one, one_smul]
    show h' (e (K x).1, (K x).2) = f x
    rw [hx0, h0]
    rfl
  · obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
    refine ⟨H ∘ Θ.symm, hH.comp Θ.symm.isEmbedding, subset_antisymm ?_ (union_subset ?_ ?_)⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hy' := (hΘ (Θ.symm y)).1 (by rw [Θ.apply_symm_apply]; exact hy)
      by_cases ht : (Θ.symm y).2 = 0
      · left
        show h' (e (Θ.symm y).1, (Θ.symm y).2) ∈ range f
        rw [ht, h0]
        exact (e _).2
      · exact .inr ⟨ψ (Θ.symm y), congrArg H (hK _ (hy'.imp_right fun h => h.resolve_left ht))⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨Θ (x, 0), (hΘ _).2 (.inr (.inl rfl)), ?_⟩
      show h' (e (Θ.symm (Θ (x, 0))).1, (Θ.symm (Θ (x, 0))).2) = f x
      rw [Θ.symm_apply_apply, h0]
      rfl
    · rintro _ ⟨x, rfl⟩
      refine ⟨Θ (K x), (hΘ _).2 ?_, congrArg H (Θ.symm_apply_apply _)⟩
      rcases le_total ‖x.1‖ (1 / 2) with hx | hx
      · exact .inr (.inr (Subtype.ext (htop x hx)))
      · exact .inl (hside x hx).1

end Canon

end
