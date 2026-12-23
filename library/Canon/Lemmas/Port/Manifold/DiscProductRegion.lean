import Canon.Lemmas.Port.Manifold.ConvexBody
import Canon.Lemmas.Port.Topology.RadialExtension
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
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

namespace Port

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

end Port

end
