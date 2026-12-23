/-
The integration cycle of a compact orbifold atlas in any universe.
-/
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.BallSimplex
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.BranchedPoint
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ComplexDuality
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.DualityTransport
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.UniverseTransfer
import Mathlib.Topology.Instances.Shrink

/-!
# The integration cycle of a compact orbifold

A compact space with an orbifold atlas is small, so it is homeomorphic to a space in `Type`.
Carried back, the fundamental cycle `z` and its multiplicity `L` count points with their weights
and give duality.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.mapHomeomorph`: charts along a homeomorphism.
* `StableMappingClass.Moduli.IsIntegrationCycle`: the properties of the cycle.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.small`: compact orbifolds are small.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_isIntegrationCycle`: existence.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

universe u v

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- A chart carried along a homeomorphism. -/
def OrbifoldChart.mapHomeomorph (c : OrbifoldChart d X) (e : X ≃ₜ Y) : OrbifoldChart d Y where
  G := c.G
  act := c.act
  source := c.source
  isOpen_source := c.isOpen_source
  convex_source := c.convex_source
  zero_mem := c.zero_mem
  act_mem := c.act_mem
  toFun := e ∘ c.toFun
  continuousOn := e.continuous.comp_continuousOn c.continuousOn
  isOpen_image U hU hUo := by
    rw [image_comp]
    exact e.isOpenMap _ (c.isOpen_image U hU hUo)
  eq_iff v hv w hw := e.injective.eq_iff.trans (c.eq_iff v hv w hw)

/-- Compatible charts stay compatible along a homeomorphism. -/
theorem OrbifoldChart.IsCompatible.mapHomeomorph {c c' : OrbifoldChart d X}
    (h : c.IsCompatible c') (e : X ≃ₜ Y) :
    (c.mapHomeomorph e).IsCompatible (c'.mapHomeomorph e) := fun U hU hUo hUne hUc => by
  obtain ⟨W, hWU, hW, hWne, φ, hφ, hinj, hmaps, heq⟩ := h U hU hUo hUne fun w hw => by
    obtain ⟨v, hv, hvw⟩ := hUc hw
    exact ⟨v, hv, e.injective hvw⟩
  exact ⟨W, hWU, hW, hWne, φ, hφ, hinj, hmaps, fun w hw => congrArg e (heq hw)⟩

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- An atlas carried along a homeomorphism. -/
theorem IsOrbifoldAtlas.mapHomeomorph (h : IsOrbifoldAtlas weight chart) (e : X ≃ₜ Y) :
    IsOrbifoldAtlas (weight ∘ e.symm) fun y => (chart (e.symm y)).mapHomeomorph e where
  apply_zero y := (congrArg e (h.apply_zero _)).trans (e.apply_symm_apply y)
  weight_eq y v hv := by
    change weight (e.symm (e ((chart (e.symm y)).toFun v))) = _
    rw [e.symm_apply_apply, h.weight_eq _ v hv]
    rfl
  compatible x y := (h.compatible (e.symm x) (e.symm y)).mapHomeomorph e

/-- **A compact orbifold is small.** -/
theorem IsOrbifoldAtlas.small [CompactSpace X] (h : IsOrbifoldAtlas weight chart) :
    Small.{0} X := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (chart x).target)
    (fun x => (chart x).isOpen_target)
    fun x _ => mem_iUnion.2 ⟨x, 0, (chart x).zero_mem, h.apply_zero x⟩
  refine small_of_surjective (f := fun q : Fin s.card × (Fin d → ℂ) =>
    (chart (s.equivFin.symm q.1)).toFun q.2) fun y => ?_
  obtain ⟨x, hx, v, -, hv⟩ := mem_iUnion₂.1 (hs (mem_univ y))
  exact ⟨(s.equivFin ⟨x, hx⟩, v), by simpa using hv⟩

/-- A cocycle supported at a point has, on a cycle with a known class there, the value of that
class. -/
theorem mul_linearCombination_eq_of_homologousRel {M Y : Type} [TopologicalSpace M]
    [TopologicalSpace Y] {n : ℕ} (E : C(Y, X)) (hE : Function.Injective E) {z : singularChain Y n}
    (ψ : C(M, Y)) {σ : C(stdSimplex ℝ (Fin (n + 1)), M)} {y : Y} {a : ℕ} {N L : ℤ} (hN : N ≠ 0)
    (hrel : HomologousRel {y}ᶜ ((N * a) • z)
      ((N * L) • singularChainPush n ψ (Finsupp.single (SingularSimplex.ofMap σ) 1)))
    {u : singularCochain X ℂ n} (hu : u ∈ singularCocyclesB ℂ X ℂ n)
    (hur : u ∈ relativeCochains ℂ X ℂ {E y}ᶜ n)
    {s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = E (ψ (σ t))) :
    (a : ℂ) * Finsupp.linearCombination ℤ u (singularChainTransport E n z) = (L : ℂ) * u s := by
  let u₀ := singularCochainTransport ℂ E n u
  have hu₀ : IsVanishingOn u₀ ({y}ᶜ : Set Y) := by
    intro τ hτ
    refine mem_relativeCochains_iff_forall.1 hur _ fun t => ?_
    rw [SingularSimplex.toMap_ofMap]
    exact fun ht => hτ t (hE ht)
  have hval : u₀ (SingularSimplex.ofMap (ψ.comp σ)) = u s := by
    refine congrArg u ?_
    beta_reduce
    rw [SingularSimplex.toMap_ofMap, ← SingularSimplex.ofMap_toMap s]
    exact congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => (hs t).symm)
  have h2 := HomologousRel.linearCombination_eq (R := ℂ) hu₀ (mem_singularCocycles_iff.1
    (singularCochainTransport_mem_singularCocyclesB E hu)) hrel
  rw [map_zsmul, map_zsmul, singularChainPush_single, Finsupp.linearCombination_single,
    one_smul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    mul_assoc, mul_assoc, ← linearCombination_singularChainTransport (R := ℂ)] at h2
  refine (mul_left_cancel₀ (Int.cast_ne_zero.2 hN) h2).trans ?_
  rw [← hval]
  rfl

/-- The cycle `z` with the multiplicity `L` **integrates over the orbifold**: a cocycle supported
at a point with a holomorphically lifted open embedding of the ball has on `z` the value
`L / weight` times its value on a positive simplex, at a branched point `L / a` times it for the
multiplicity `a` of the sheets, every cycle avoiding a closed set has a dual cocycle vanishing
near that set, and `z` gives duality on every open set. -/
structure IsIntegrationCycle (weight : X → ℕ) (chart : X → OrbifoldChart d X)
    (z : singularChain X (2 * d)) (L : ℤ) : Prop where
  /-- The multiplicity is not zero. -/
  ne_zero : L ≠ 0
  /-- It is a cycle. -/
  boundary_eq_zero : singularChainBoundary X (2 * d) z = 0
  /-- Points count with their weights. -/
  counts_point : ∀ (φ : Metric.ball (0 : Fin d → ℂ) 1 → X), IsOpenEmbedding φ →
    ∀ (U : Set (Fin d → ℂ)) (hUb : U ⊆ Metric.ball 0 1), IsOpen U → (0 : Fin d → ℂ) ∈ U →
    ∀ (f : (Fin d → ℂ) → (Fin d → ℂ)), DifferentiableOn ℂ f U →
      MapsTo f U (chart (φ ⟨0, Metric.mem_ball_self one_pos⟩)).source →
      (∀ b (hb : b ∈ U),
        (chart (φ ⟨0, Metric.mem_ball_self one_pos⟩)).toFun (f b) = φ ⟨b, hUb hb⟩) →
    ∀ p, ModuliIntersectionData.IsPositiveSimplexAtZero p →
    ∀ s, ModuliIntersectionData.IsAffineSimplex φ p s →
    ∀ u ∈ singularCocyclesB ℂ X ℂ (2 * d),
      u ∈ relativeCochains ℂ X ℂ {φ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ (2 * d) →
      (weight (φ ⟨0, Metric.mem_ball_self one_pos⟩) : ℂ) * Finsupp.linearCombination ℤ u z =
        (L : ℂ) * u s
  /-- Branched points count with the multiplicity of their sheets. -/
  counts_branched : ∀ (φ : C(Metric.ball (0 : Fin d → ℂ) 1, X)),
    (∀ b, φ b = φ ⟨0, Metric.mem_ball_self one_pos⟩ → (b : Fin d → ℂ) = 0) →
    ∀ a, HasSheets weight chart φ a →
    ∀ p, ModuliIntersectionData.IsPositiveSimplexAtZero p →
    ∀ s, ModuliIntersectionData.IsAffineSimplex φ p s →
    ∀ u ∈ singularCocyclesB ℂ X ℂ (2 * d),
      u ∈ relativeCochains ℂ X ℂ {φ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ (2 * d) →
      (a : ℂ) * Finsupp.linearCombination ℤ u z = (L : ℂ) * u s
  /-- A cycle avoiding a closed set has a dual cocycle vanishing near it. -/
  exists_dual : d ≠ 0 → ∀ k l, l + k = 2 * d → ∀ S : Set X, IsClosed S →
    ∀ w ∈ singularChainsIn X Sᶜ l, singularChainBoundary X l w = 0 →
      ∃ ψ ∈ singularCocyclesB ℂ X ℂ k, (∃ V, IsOpen V ∧ S ⊆ V ∧ IsVanishingOn ψ V) ∧
        ∀ γ ∈ singularCocyclesB ℂ X ℂ l,
          Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) l k (2 * d) γ ψ) z =
            Finsupp.linearCombination ℤ γ w
  /-- It gives duality on every open set. -/
  isCycleDualityOn : d ≠ 0 → ∀ W : Set X, IsOpen W → IsCycleDualityOn z W

variable [T2Space X] [CompactSpace X]

/-- **Existence of an integration cycle.** -/
theorem IsOrbifoldAtlas.exists_isIntegrationCycle (h : IsOrbifoldAtlas weight chart) :
    ∃ zL : singularChain X (2 * d) × ℤ, IsIntegrationCycle weight chart zL.1 zL.2 := by
  have := h.small
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  have : T2Space (Shrink.{0} X) := e.t2Space
  have : CompactSpace (Shrink.{0} X) := e.compactSpace
  let E : C(X, Shrink.{0} X) := e
  let E' : C(Shrink.{0} X, X) := e.symm
  have hEE' : ∀ y, E (E' y) = y := e.apply_symm_apply
  have hE'E : ∀ x, E' (E x) = x := e.symm_apply_apply
  have h₀ := h.mapHomeomorph e
  obtain ⟨z, L, hL, hz, hc⟩ := h₀.exists_fundamentalCycle
  refine ⟨(singularChainTransport E' (2 * d) z, L), hL,
    singularChainBoundary_transport_eq_zero E' hz, ?_, ?_, fun hd k l hkl S hS w hwS hw => ?_,
    fun hd W hW => (h₀.isCycleDualityOn hd hL hz hc (hW.preimage e.symm.continuous)).transport
      e.symm hz hW⟩
  · intro φ hφ U hUb hU h0 f hf hfs heq p hp s hs u hu hur
    set x := φ ⟨0, Metric.mem_ball_self one_pos⟩ with hx
    let φ₀ : Metric.ball (0 : Fin d → ℂ) 1 → Shrink.{0} X := e ∘ φ
    have hφ₀ : IsOpenEmbedding φ₀ := e.isOpenEmbedding.comp hφ
    have hcx : ((chart x).mapHomeomorph e).IsChartClass z L := by
      have h1 := hc (e x)
      rwa [e.symm_apply_apply] at h1
    obtain ⟨σ, hσ, hor⟩ := exists_ballSimplex hφ₀ hp
    obtain ⟨N, hN, hrel⟩ := OrbifoldChart.exists_homologousRel_of_lift (ballChart φ₀ hφ₀)
      ((chart x).mapHomeomorph e)
      (fun a b hab => hφ₀.injective
        (((ballChart_map hφ₀ a).symm.trans hab).trans (ballChart_map hφ₀ b)))
      hz hcx hU h0 hUb hf hfs
      (fun b hb => (congrArg e (heq b hb)).trans (ballChart_map hφ₀ ⟨b, hUb hb⟩).symm)
      ((congrArg e (h.apply_zero x)).trans
        (ballChart_map hφ₀ ⟨0, Metric.mem_ball_self one_pos⟩).symm) hor
    rw [show Nat.card ((chart x).mapHomeomorph e).G = weight x from h.natCard_group x] at hrel
    refine mul_linearCombination_eq_of_homologousRel E' e.symm.injective (ballChart φ₀ hφ₀).map
      hN hrel hu ?_ fun t => (toMap_eq_of_isAffineSimplex hs (fun t => σ t) hσ t).trans
        ((e.symm_apply_apply _).symm.trans (congrArg e.symm (ballChart_map hφ₀ (σ t)).symm))
    rwa [show E' ((ballChart φ₀ hφ₀).map ⟨0, (ballChart φ₀ hφ₀).zero_mem⟩) = x from
      (congrArg e.symm (ballChart_map hφ₀ _)).trans (e.symm_apply_apply _)]
  · intro φ hfib a ha p hp s hs u hu hur
    obtain ⟨σ, hσ, hor⟩ := exists_ballSimplex IsOpenEmbedding.id hp
    have ha₀ : HasSheets (weight ∘ e.symm) (fun y => (chart (e.symm y)).mapHomeomorph e)
        (E.comp φ) a := fun O hO hO0 => by
      obtain ⟨x, hxO, F, hF, haF, hsheet⟩ := ha (E ⁻¹' O) (hO.preimage E.continuous) hO0
      refine ⟨e x, hxO, F, fun b => (hF b).trans (and_congr_left' e.injective.eq_iff.symm), ?_,
        fun b hb => ?_⟩
      · rw [haF, Function.comp_apply, e.symm_apply_apply]
      · obtain ⟨U, hU, hUo, hbU, hemb, f, hf, hfs, heq⟩ := hsheet b hb
        refine ⟨U, hU, hUo, hbU, e.isOpenEmbedding.comp hemb, f, hf, ?_, ?_⟩ <;>
          simp only [e.symm_apply_apply]
        exacts [hfs, fun v hv => congrArg e (heq v hv)]
    obtain ⟨N, hN, hrel⟩ := h₀.exists_homologousRel_of_hasSheets hz hc (E.comp φ)
      (fun b hb => hfib b (e.injective hb)) ha₀ hor
    refine mul_linearCombination_eq_of_homologousRel E' e.symm.injective (E.comp φ) hN hrel hu
      ?_ fun t => (toMap_eq_of_isAffineSimplex hs (fun t => σ t) hσ t).trans (hE'E _).symm
    rwa [ContinuousMap.comp_apply, hE'E]
  · have hW : IsOpen (E '' S)ᶜ := (e.isClosed_image.2 hS).isOpen_compl
    obtain ⟨ψ, hψ, ⟨V, hV, hSV, hψV⟩, hdual⟩ :=
      (h₀.isCycleDualityOn hd hL hz hc hW).exists_dual_cocycle hz hW hkl
        (w := singularChainTransport E l w)
        (singularChainTransport_mem (fun x hx ⟨x', hx', hxx⟩ => hx (e.injective hxx ▸ hx')) hwS)
        (singularChainBoundary_transport_eq_zero E hw)
    refine ⟨singularCochainTransport ℂ E k ψ, singularCochainTransport_mem_singularCocyclesB E hψ,
      ⟨E ⁻¹' V, hV.preimage E.continuous, fun x hx => hSV (by
        rw [compl_compl]
        exact mem_image_of_mem _ hx), fun σ hσ => hψV _ fun t => ?_⟩, fun γ hγ => ?_⟩
    · rw [SingularSimplex.toMap_ofMap]
      exact hσ t
    · rw [linearCombination_singularChainTransport (R := ℂ), singularCochainTransport_cochainCupAux,
        singularCochainTransport_leftInverse hEE', hdual _
          (singularCochainTransport_mem_singularCocyclesB E' hγ),
        ← linearCombination_singularChainTransport, singularChainTransport_leftInverse hE'E]

end StableMappingClass.Moduli
