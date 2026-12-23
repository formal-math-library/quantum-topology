/-
Cocycles supported at the centre of an orbifold chart, and their integral.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LiftedBall
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.SmallSimplex

/-!
# Cocycles at the centre of a chart

The image of the orientation at the centre of an orbifold chart is not a torsion class, so some
cocycle vanishing off the centre has the value one on it.  Its integral is the inverse of the order
of the group of the chart.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_centreCocycle`: the cocycle.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_centreCocycle`: the integral.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- A cochain vanishes when it vanishes on an open and closed set and off it. -/
theorem eq_zero_of_isClopen {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) {k : ℕ}
    {φ : singularCochain X ℂ k} (h₁ : IsVanishingOn φ A) (h₂ : IsVanishingOn φ Aᶜ) : φ = 0 :=
  funext fun σ => (forall_toMap_mem_or_of_isClopen_preimage σ
    (hA.preimage (SingularSimplex.toMap σ).continuous) fun _ => em _).elim (h₁ σ) (h₂ σ)

namespace OrbifoldChart

section

variable {d : ℕ} {X : Type} [TopologicalSpace X] (c : OrbifoldChart d X)

/-- The centre of the domain. -/
def centre : c.source :=
  ⟨0, c.zero_mem⟩

/-- The group fixes the centre. -/
theorem smul_centre (γ : c.G) : γ • c.centre = c.centre :=
  Subtype.ext (map_zero (c.act γ))

/-- The centre is the only point over its image. -/
theorem eq_centre {v : c.source} (h : c.map v = c.map c.centre) : v = c.centre := by
  obtain ⟨γ, hγ⟩ := (c.map_eq_iff _ _).1 h.symm
  rw [← hγ, c.smul_centre]

/-- The sum of the translates of the orientation at the centre. -/
theorem homologousRel_transferSum {g : singularChain c.source (2 * d)}
    (hg : c.orientation g c.centre) :
    HomologousRel {c.centre}ᶜ (transferSum c.G (2 * d) g) ((Nat.card c.G : ℤ) • g) := by
  classical
  have h : ∀ s : Finset c.G, HomologousRel {c.centre}ᶜ
      (∑ γ ∈ s, singularChainPush (2 * d) (translateMap c.G γ) g) ((s.card : ℤ) • g) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using HomologousRel.refl _ _
    | insert γ s hγ ih =>
      rw [Finset.sum_insert hγ, Finset.card_insert_of_notMem hγ, Nat.cast_succ, add_comm (_ : ℤ),
        add_smul, one_smul]
      refine (c.isOrientation_orientation.homologousRel ?_ hg).add ih
      have := c.mapsOrientation_translate γ g c.centre hg
      rwa [show translateMap c.G γ c.centre = c.centre from c.smul_centre γ] at this
  have h1 := h Finset.univ
  rwa [← transferSum_apply, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1

/-- **The image of the orientation at the centre is not a torsion class.** -/
theorem eq_zero_of_homologousRel_push [T2Space X] (hd : d ≠ 0) {g : singularChain c.source (2 * d)}
    (hg : c.orientation g c.centre) {a : ℤ}
    (ha : HomologousRel {c.map c.centre}ᶜ (a • singularChainPush (2 * d) c.map g) 0) : a = 0 := by
  have hO := c.isOrientation_orientation
  obtain ⟨b, hb⟩ := exists_isOrientedFundamentalChain hO (isCompact_singleton (x := c.centre))
  have hdg : singularChainBoundary c.source (2 * d) g ∈
      singularChainsIn c.source {c.centre}ᶜ (2 * d - 1) :=
    boundary_mem_of_homologousRel hb.1 (hO.homologousRel (hb.2 _ rfl) hg)
  rw [← map_zsmul] at ha
  obtain ⟨r, hr, u, hu, hru⟩ := exists_boundary_eq_of_homologousRel isClosed_singleton
    c.isOpen_target (singleton_subset_iff.2 (c.range_map.subset (mem_range_self c.centre)))
    (singularChainPush_mem_singularChainsIn_of_forall _ c.map
      (fun x => c.range_map.subset (mem_range_self x)) _) (Submodule.zero_mem _) ha
  obtain ⟨N, hN, w, -, u', hu', hw⟩ := exists_relativeBoundary_transferSum
    (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
    c.isOpenMap_map c.map_eq_iff (c.isOpen_target.inter isOpen_compl_singleton) c.isOpen_target
    inter_subset_left c.range_map.symm.subset (z' := a • g)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => c.range_map.subset (mem_range_self _))
    (by
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ (singularChainsIn_mono (show ({c.centre}ᶜ : Set c.source) ⊆
        c.map ⁻¹' (c.target ∩ {c.map c.centre}ᶜ) from fun x hx =>
          ⟨c.range_map.subset (mem_range_self x), fun h => hx (c.eq_centre h)⟩) _ hdg))
    (Submodule.neg_mem _ hr) (Submodule.neg_mem _ hu) (by
      rw [map_neg, succBoundary, hru]
      abel)
  have h1 : HomologousRel {c.centre}ᶜ (N • transferSum c.G (2 * d) (a • g)) 0 :=
    ⟨-w, -u', Submodule.neg_mem _ (singularChainsIn_mono
      (fun x hx hxw => hx.2 (congrArg c.map hxw)) _ hu'), by
      rw [← hw, map_neg, succBoundary]
      abel⟩
  have h2 := (((c.homologousRel_transferSum hg).zsmul (N * a)).symm.trans (by
    rwa [mul_smul, ← map_zsmul]))
  rw [smul_smul] at h2
  have h3 := hO.eq_zero_of_homologousRel_zsmul (show 2 * d ≠ 0 by omega) hg h2
  simpa [hN, Nat.card_pos.ne'] using h3

end

variable {X : Type} [TopologicalSpace X]

section

variable (c : OrbifoldChart 0 X)

/-- The domain of a chart of dimension zero is a point. -/
theorem map_eq_centre (v : c.source) : c.map v = c.map c.centre :=
  congrArg c.map (Subsingleton.elim _ _)

/-- The target of a chart of dimension zero is open and closed. -/
theorem isClopen_centre [T2Space X] : IsClopen {c.map c.centre} := by
  refine ⟨isClosed_singleton, ?_⟩
  rw [show {c.map c.centre} = c.target from ?_]
  · exact c.isOpen_target
  · rw [← c.range_map]
    exact Subset.antisymm (singleton_subset_iff.2 (mem_range_self _))
      (range_subset_iff.2 c.map_eq_centre)

/-- A cocycle at the centre of a chart of dimension zero. -/
theorem exists_centreCocycle_of_dim_zero [T2Space X] :
    ∃ ω : singularCochain X ℂ (2 * 0), singularCoboundary ℂ X ℂ (2 * 0) ω = 0 ∧
      IsVanishingOn ω {c.map c.centre}ᶜ ∧ ∀ g, c.orientation g c.centre →
        Finsupp.linearCombination ℤ ω (singularChainPush (2 * 0) c.map g) = 1 := by
  have hc := c.isClopen_centre
  have h0 : IsVanishingOn (restrictCochain {c.map c.centre} (constantCocycle ℂ X (1 : ℂ)).1)
      {c.map c.centre}ᶜ := isVanishingOn_restrictCochain fun σ hσ =>
    absurd (hσ (stdSimplex.vertex 0)).1 (hσ (stdSimplex.vertex 0)).2
  have h1 : singularCoboundary ℂ X ℂ 0
      (restrictCochain {c.map c.centre} (constantCocycle ℂ X (1 : ℂ)).1) = 0 := by
    refine eq_zero_of_isClopen hc ?_ (h0.singularCoboundary ℂ)
    have := (isVanishingOn_restrictCochain_sub (W := {c.map c.centre})
      (constantCocycle ℂ X (1 : ℂ)).1).singularCoboundary ℂ
    rwa [map_sub, mem_singularCocycles_iff.1 (constantCocycle ℂ X (1 : ℂ)).2, sub_zero] at this
  refine ⟨_, h1, h0, fun g hg => ?_⟩
  obtain ⟨e, a, ha, t₀, b, -, -, -, -, -, -, h⟩ := hg
  refine (HomologousRel.linearCombination_eq (R := ℂ) h0 h1 (homologousRel_push c.map
    (S := {c.centre}ᶜ) (T := {c.map c.centre}ᶜ) (fun v hv hv' => hv (c.eq_centre hv'))
    h)).symm.trans ?_
  rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul]
  exact if_pos fun t => c.map_eq_centre _

/-- The value at the point of a chart of dimension zero. -/
theorem apply_eq_one_of_dim_zero {ω : singularCochain X ℂ (2 * 0)}
    (hω : ∀ g, c.orientation g c.centre →
      Finsupp.linearCombination ℤ ω (singularChainPush (2 * 0) c.map g) = 1)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * 0⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = c.map c.centre) : ω s = 1 := by
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 0
  obtain ⟨σ, -, hor⟩ := c.exists_smallSimplex c.centre one_pos hp fun v _ => by
    rw [Subsingleton.elim (_ + _) 0]
    exact c.zero_mem
  have h := hω _ hor
  rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul] at h
  rw [← h]
  exact congrArg ω (SingularSimplex.ext_toMap fun t => (hs t).trans (c.map_eq_centre _).symm)

end

/-- **A cocycle at the centre of a chart**: it vanishes off the centre and has the value one on the
image of the orientation there. -/
theorem exists_centreCocycle {d : ℕ} (c : OrbifoldChart d X) [T2Space X] :
    ∃ ω : singularCochain X ℂ (2 * d), singularCoboundary ℂ X ℂ (2 * d) ω = 0 ∧
      IsVanishingOn ω {c.map c.centre}ᶜ ∧ ∀ g, c.orientation g c.centre →
        Finsupp.linearCombination ℤ ω (singularChainPush (2 * d) c.map g) = 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact c.exists_centreCocycle_of_dim_zero
  have hO := c.isOrientation_orientation
  obtain ⟨b, hb⟩ := exists_isOrientedFundamentalChain hO (isCompact_singleton (x := c.centre))
  obtain ⟨ω, hω, hω0, hω1⟩ := exists_cocycle_eq_one fun a ha =>
    c.eq_zero_of_homologousRel_push hd (hb.2 _ rfl) (a := a) ha
  refine ⟨ω, hω, hω0, fun g hg => hω1 ▸ HomologousRel.linearCombination_eq (R := ℂ) hω0 hω ?_⟩
  exact homologousRel_push c.map (S := {c.centre}ᶜ) (T := {c.map c.centre}ᶜ)
    (fun v hv h => hv (c.eq_centre h))
    (hO.homologousRel hg (hb.2 _ rfl))

end OrbifoldChart

/-- The integral of a cocycle at a point of an orbifold of dimension zero. -/
theorem IsOrbifoldAtlas.integral_centreCocycle_of_dim_zero {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {weight : X → ℕ} {chart : X → OrbifoldChart 0 X}
    (h : IsOrbifoldAtlas weight chart) (x : X) (ω : singularCocyclesB ℂ X ℂ (2 * 0))
    (hω : IsVanishingOn ω.1 {x}ᶜ) (hω1 : ∀ g, (chart x).orientation g (chart x).centre →
      Finsupp.linearCombination ℤ ω.1 (singularChainPush (2 * 0) (chart x).map g) = 1) :
    h.integral (ComplexCohomology.of (2 * 0) (Submodule.Quotient.mk ω)) = (weight x : ℂ)⁻¹ := by
  have hx : (chart x).map (chart x).centre = x := h.apply_zero x
  have hφ : IsOpenEmbedding fun _ : Metric.ball (0 : Fin 0 → ℂ) 1 => x := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
      (Function.injective_of_subsingleton _) fun U _ => ?_
    rcases U.eq_empty_or_nonempty with rfl | hU
    · rw [image_empty]
      exact isOpen_empty
    · rw [hU.image_const, ← hx]
      exact (chart x).isClopen_centre.2
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 0
  obtain ⟨s, hs⟩ := exists_isAffineSimplex hφ.continuous hp
  have h1 := h.countsPoint_integral hφ Metric.isOpen_ball (Metric.mem_ball_self one_pos) Subset.rfl
    (f := fun _ => 0) (differentiableOn_const _) (fun _ _ => (chart x).zero_mem)
    (fun _ _ => h.apply_zero x) p hp s hs ω (mem_relativeCochains_iff_isVanishingOn.2 hω)
  exact eq_inv_of_mul_eq_one_left (h1.trans ((chart x).apply_eq_one_of_dim_zero hω1 fun t =>
    (hs t (sum_complex_mem_ball hp.1 t)).trans hx.symm))

/-- **The integral of a cocycle at the centre of a chart** is the inverse of the order of the
group. -/
theorem IsOrbifoldAtlas.integral_centreCocycle {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {weight : X → ℕ} {chart : X → OrbifoldChart d X}
    (h : IsOrbifoldAtlas weight chart) (x : X) (ω : singularCocyclesB ℂ X ℂ (2 * d))
    (hω : IsVanishingOn ω.1 {x}ᶜ) (hω1 : ∀ g, (chart x).orientation g (chart x).centre →
      Finsupp.linearCombination ℤ ω.1 (singularChainPush (2 * d) (chart x).map g) = 1) :
    h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk ω)) = (weight x : ℂ)⁻¹ := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact h.integral_centreCocycle_of_dim_zero x ω hω hω1
  have hx : (chart x).map (chart x).centre = x := h.apply_zero x
  obtain ⟨z, L, hL, hz, hc⟩ := h.exists_fundamentalCycle
  obtain ⟨b, hb⟩ := exists_isOrientedFundamentalChain (chart x).isOrientation_orientation
    (K := (chart x).map ⁻¹' {x}) ((chart x).isCompact_preimage isCompact_singleton
      (singleton_subset_iff.2 ((chart x).range_map.subset ⟨_, hx⟩)))
  obtain ⟨N, hN, hrel⟩ := hc x {x} isCompact_singleton
    (singleton_subset_iff.2 ((chart x).range_map.subset ⟨_, hx⟩)) b hb
  have h1 := hrel.linearCombination_eq (R := ℂ) hω (mem_singularCocycles_iff.1 ω.2)
  rw [map_zsmul, map_zsmul, hω1 b (hb.2 _ hx), h.natCard_group x, zsmul_eq_mul, zsmul_eq_mul,
    mul_one, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc] at h1
  have h2 := mul_left_cancel₀ (Int.cast_ne_zero.2 hN) h1
  have hw : (weight x : ℂ) ≠ 0 := by
    rw [← h.natCard_group x]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [h.integral_eq_evalCycle hd hL hz hc, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (Int.cast_ne_zero.2 hL), ← h2]
  field_simp

end StableMappingClass.Moduli
