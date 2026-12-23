/-
Cochains of an orbifold and their pull-backs to the domains of charts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ChartCochains
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.IntegrationCycle

/-!
# Pull-backs to the domain of a chart

A cochain of an orbifold is pulled back to the domain of a chart and extended by zero to `ℂ^d`.  By
the transfer of relative cycles a cocycle vanishing off a closed set `S` kills the relative cycles
of an open subset of the target exactly when its pull-back kills those of the preimage, for the
preimage of `S`.

## Main definitions

* `StableMappingClass.Moduli.pullOn`: the pull-back along a map on a subset, extended by zero.
* `StableMappingClass.Moduli.OrbifoldChart.pullCochain`: the pull-back to `ℂ^d`.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.killsRelCycles_of_pullCochain`: descent.
* `StableMappingClass.Moduli.OrbifoldChart.killsRelCycles_pullCochain`: the converse.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

universe u

noncomputable section

namespace StableMappingClass.Moduli

section Pull

variable {X : Type u} [TopologicalSpace X] {M : Type} [TopologicalSpace M] {U W' : Set M}
  {S W : Set X} {S' : Set M} {k : ℕ}

/-- The pull-back of a cochain along a map on a subset, extended by zero. -/
def pullOn (f : C(U, X)) (T : singularCochain X ℂ k) : singularCochain M ℂ k :=
  extendByZero U (singularCochainTransport ℂ f k T)

variable (f : C(U, X))

/-- The pull-back vanishes on the simplices of the subset mapped where the cochain vanishes. -/
theorem isVanishingOn_pullOn {T : singularCochain X ℂ k} {A : Set X} (h : IsVanishingOn T A) :
    IsVanishingOn (pullOn f T) {v | ∃ hv : v ∈ U, f ⟨v, hv⟩ ∈ A} := fun σ hσ => by
  rw [pullOn, extendByZero_apply_of_mem _ σ fun t => (hσ t).1]
  refine h _ fun t => ?_
  rw [SingularSimplex.toMap_ofMap]
  exact (hσ t).2

/-- Pull-back commutes with the coboundary on the subset. -/
theorem pullOn_singularCoboundary (T : singularCochain X ℂ k) :
    IsVanishingOn (singularCoboundary ℂ M ℂ k (pullOn f T) -
      pullOn f (singularCoboundary ℂ X ℂ k T)) U := by
  have h : ∀ {j : ℕ} (φ : singularCochain U ℂ j),
      singularCochainMap ℂ ℂ j (subsetInclusion U) (extendByZero U φ) = φ :=
    fun φ => funext fun τ => extendByZero_singularSimplexMap φ τ
  refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
  change singularCochainMap ℂ ℂ (k + 1) (subsetInclusion U) (_ - _) τ = 0
  rw [map_sub, singularCochainMap_singularCoboundary, pullOn, pullOn, h, h,
    singularCochainTransport_singularCoboundary, sub_self]
  rfl

/-- The pull-back of a cocycle vanishing off a set. -/
theorem isRelCocycleOn_pullOn (hW' : W' ⊆ U) (hW : ∀ v : U, (v : M) ∈ W' → f v ∈ W)
    (hS : ∀ v : U, (v : M) ∈ W' → (v : M) ∉ S' → f v ∉ S) {T : singularCochain X ℂ k}
    (hT : IsRelCocycleOn S W T) : IsRelCocycleOn S' W' (pullOn f T) := by
  refine ⟨(isVanishingOn_pullOn f hT.1).mono fun v hv =>
    ⟨hW' hv.1, hW _ hv.1, hS _ hv.1 hv.2⟩, ?_⟩
  have := ((pullOn_singularCoboundary f T).mono hW').add
    ((isVanishingOn_pullOn f hT.2).mono fun v hv => ⟨hW' hv, hW ⟨v, hW' hv⟩ hv⟩)
  rwa [sub_add_cancel] at this

/-- The value of the pull-back on a chain of the subset. -/
theorem value_pullOn (T : singularCochain X ℂ k) (b : singularChain U k) :
    Finsupp.linearCombination ℤ (pullOn f T) (singularChainPush k (subsetInclusion U) b) =
      Finsupp.linearCombination ℤ T (singularChainTransport f k b) := by
  rw [linearCombination_singularChainTransport (R := ℂ),
    ← linearCombination_singularCochainMap_eq (R := ℂ)]
  congr 2
  exact funext fun τ => extendByZero_singularSimplexMap _ τ

/-- A cochain killing the relative cycles below has a pull-back killing those above. -/
theorem killsRelCycles_pullOn (hW' : W' ⊆ U) (hW : ∀ v : U, (v : M) ∈ W' → f v ∈ W)
    (hS : ∀ v : U, (v : M) ∈ W' → (v : M) ∉ S' → f v ∉ S) {T : singularCochain X ℂ k}
    (h : KillsRelCycles S W T) : KillsRelCycles S' W' (pullOn f T) := by
  intro z hz hdz
  obtain ⟨b, rfl⟩ := exists_eq_push_subset (singularChainsIn_mono hW' k hz)
  have hdb := boundary_mem_of_push hdz
  rw [value_pullOn]
  refine h _ (singularChainTransport_mem (S := Subtype.val ⁻¹' W') (fun v hv => hW v hv)
    ((mem_singularChainsIn_iff b).2 fun σ hσ t => ?_)) ?_
  · have hinj : Function.Injective (singularSimplexMap k (subsetInclusion U)) :=
      fun a b hab => SingularSimplex.ext_toMap fun s =>
        Subtype.ext (congrArg (fun τ => SingularSimplex.toMap τ s) hab)
    classical
    refine (mem_singularChainsIn_iff _).1 hz (singularSimplexMap k (subsetInclusion U) σ) ?_ t
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hσ
  · rcases k with _ | j
    · exact Submodule.zero_mem _
    rw [singularChainBoundary_transport]
    exact singularChainTransport_mem (T := W \ S) (fun v hv => ⟨hW v hv.1, hS v hv.1 hv.2⟩) hdb

/-- Pull-back respects differences. -/
theorem pullOn_sub (T T' : singularCochain X ℂ k) :
    pullOn f (T - T') = pullOn f T - pullOn f T' := funext fun σ => by
  simp only [pullOn, extendByZero, Pi.sub_apply, map_sub]
  split_ifs <;> simp

/-- Pull-back respects multiples. -/
theorem pullOn_smul (r : ℂ) (T : singularCochain X ℂ k) :
    pullOn f (r • T) = r • pullOn f T := funext fun σ => by
  simp only [pullOn, extendByZero, Pi.smul_apply, map_smul]
  split_ifs <;> simp

end Pull

namespace OrbifoldChart

variable {d k : ℕ} {X : Type u} [TopologicalSpace X] (c : OrbifoldChart d X)
  {S W : Set X} {S' : Set (Fin d → ℂ)}

/-- The pull-back of a cochain to the domain, extended by zero to `ℂ^d`. -/
def pullCochain (T : singularCochain X ℂ k) : singularCochain (Fin d → ℂ) ℂ k :=
  pullOn c.map T

/-- The part of the domain over an open set is open. -/
theorem isOpen_over (hW : IsOpen W) : IsOpen (c.source ∩ c.toFun ⁻¹' W) :=
  c.continuousOn.isOpen_inter_preimage c.isOpen_source hW

/-- A chart shrunk, around its centre, into an open set. -/
theorem exists_restrict {O : Set X} (hO : IsOpen O) (hmem : c.toFun 0 ∈ O) :
    ∃ c' : OrbifoldChart d X, c'.toFun = c.toFun ∧ c'.source ⊆ c.source ∧ c'.target ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_over hO) 0 ⟨c.zero_mem, hmem⟩
  set B : Set (Fin d → ℂ) := ⋂ γ : c.G, c.act γ ⁻¹' Metric.ball 0 r
  have hBball : B ⊆ Metric.ball 0 r := fun v hv => by
    have h := mem_iInter.1 hv 1
    rw [map_one] at h
    exact h
  have hBsrc : B ⊆ c.source := fun v hv => (hball (hBball hv)).1
  let c' : OrbifoldChart d X :=
    { G := c.G
      act := c.act
      source := B
      isOpen_source := isOpen_iInter_of_finite fun γ =>
        Metric.isOpen_ball.preimage (c.act γ).continuous
      convex_source := convex_iInter fun γ => (convex_ball (0 : Fin d → ℂ) r).linear_preimage
        ((c.act γ).toLinearEquiv.toLinearMap.restrictScalars ℝ)
      zero_mem := mem_iInter.2 fun γ => by simp [hr]
      act_mem := fun δ v hv => mem_iInter.2 fun γ => by
        have h := mem_iInter.1 hv (γ * δ)
        rwa [map_mul] at h
      toFun := c.toFun
      continuousOn := c.continuousOn.mono hBsrc
      isOpen_image := fun U hU => c.isOpen_image U (hU.trans hBsrc)
      eq_iff := fun v hv w hw => c.eq_iff v (hBsrc hv) w (hBsrc hw) }
  exact ⟨c', rfl, hBsrc, image_subset_iff.2 fun v hv => (hball (hBball hv)).2⟩

/-- The pull-back of a cocycle vanishing off `S` is one vanishing off its preimage. -/
theorem isRelCocycleOn_pullCochain (hS : ∀ v ∈ c.source, c.toFun v ∈ S ↔ v ∈ S')
    {T : singularCochain X ℂ k} (hT : IsRelCocycleOn S W T) :
    IsRelCocycleOn S' (c.source ∩ c.toFun ⁻¹' W) (c.pullCochain T) :=
  isRelCocycleOn_pullOn _ inter_subset_left (fun _ hv => hv.2)
    (fun v _ hv h => hv ((hS v v.2).1 h)) hT

/-- A cochain killing the relative cycles below has a pull-back killing those of the domain. -/
theorem killsRelCycles_pullCochain (hS : ∀ v ∈ c.source, c.toFun v ∈ S ↔ v ∈ S')
    {T : singularCochain X ℂ k} (h : KillsRelCycles S W T) :
    KillsRelCycles S' (c.source ∩ c.toFun ⁻¹' W) (c.pullCochain T) :=
  killsRelCycles_pullOn _ inter_subset_left (fun _ hv => hv.2)
    (fun v _ hv h => hv ((hS v v.2).1 h)) h

variable [Small.{0} X]

/-- **Descent.**  A cocycle on an open subset of the target kills the relative cycles when its
pull-back does. -/
theorem killsRelCycles_of_pullCochain (hSc : IsClosed S)
    (hS : ∀ v ∈ c.source, c.toFun v ∈ S ↔ v ∈ S') (hW : IsOpen W) (hWc : W ⊆ c.target)
    {T : singularCochain X ℂ k} (hT : IsRelCocycleOn S W T)
    (h : KillsRelCycles S' (c.source ∩ c.toFun ⁻¹' W) (c.pullCochain T)) :
    KillsRelCycles S W T := by
  intro z hz hdz
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  let E : C(X, Shrink.{0} X) := e
  let E' : C(Shrink.{0} X, X) := e.symm
  have hE'E : ∀ x, E' (E x) = x := e.symm_apply_apply
  let c₀ := c.mapHomeomorph e
  let T₀ := singularCochainTransport ℂ E' k T
  have hval : Finsupp.linearCombination ℤ T z =
      Finsupp.linearCombination ℤ T₀ (singularChainTransport E k z) := by
    rw [linearCombination_singularChainTransport (R := ℂ),
      singularCochainTransport_leftInverse hE'E]
  have hvan : ∀ {j : ℕ} {A : Set X} {φ : singularCochain X ℂ j}, IsVanishingOn φ A →
      IsVanishingOn (singularCochainTransport ℂ E' j φ) (E' ⁻¹' A) := fun hφ σ hσ =>
    hφ _ fun t => by rw [SingularSimplex.toMap_ofMap]; exact hσ t
  have hrange : E' ⁻¹' W ⊆ range c₀.map := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := hWc hy
    exact ⟨⟨v, hv⟩, (congrArg e hvy).trans (e.apply_symm_apply y)⟩
  obtain ⟨N, hN, b, hb, hdb, r, hr, u, hu, hNz⟩ := exists_relativeCycle_lift
    (G := c₀.G) (L := c₀.realAct) c₀.isOpenEmbedding_coord c₀.coord_smul (q := c₀.map)
    c₀.isOpenMap_map c₀.map_eq_iff ((hW.sdiff hSc).preimage E'.continuous)
    (hW.preimage E'.continuous) (preimage_mono sdiff_subset) hrange
    (z := singularChainTransport E k z)
    (singularChainTransport_mem (fun x hx => show E' (E x) ∈ W by rwa [hE'E]) hz)
    (by
      rcases k with _ | j
      · exact Submodule.zero_mem _
      · rw [singularChainBoundary_transport]
        exact singularChainTransport_mem (fun x hx => show E' (E x) ∈ W \ S by rwa [hE'E]) hdz)
  have e1 := congrArg (Finsupp.linearCombination ℤ T₀) hNz
  have hu0 : Finsupp.linearCombination ℤ T₀ u = 0 := (hvan hT.1).linearCombination_eq_zero hu
  have hr0 : Finsupp.linearCombination ℤ T₀ (succBoundary (Shrink.{0} X) k r) = 0 := by
    rw [succBoundary, ← linearCombination_singularCoboundary_eq (R := ℂ),
      ← singularCochainTransport_singularCoboundary]
    exact IsVanishingOn.linearCombination_eq_zero (hvan hT.2) hr
  have key : ∀ b' : singularChain c.source k,
      b' ∈ singularChainsIn c.source {v | c.toFun v ∈ W} k →
      singularChainBoundary c.source k b' ∈
        singularChainsIn c.source {v | c.toFun v ∈ W \ S} (k - 1) →
      Finsupp.linearCombination ℤ T (singularChainTransport c.map k b') = 0 := by
    intro b' hb' hdb'
    rw [← value_pullOn]
    refine h _ (singularChainPush_mem_singularChainsIn _ _
      (T := c.source ∩ c.toFun ⁻¹' W) (fun v hv => ⟨v.2, hv⟩) hb') ?_
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (T := (c.source ∩ c.toFun ⁻¹' W) \ S')
      (fun v hv => ⟨⟨v.2, hv.1⟩, fun h => hv.2 ((hS v v.2).2 h)⟩) hdb'
  have hE : ∀ v : c.source, E' (c₀.map v) = c.toFun v := fun v => e.symm_apply_apply _
  have hb0 : Finsupp.linearCombination ℤ T₀ (singularChainPush k c₀.map b) = 0 := by
    have hpull : singularCochainMap ℂ ℂ k c₀.map T₀ =
        singularCochainTransport ℂ c.map k T :=
      funext fun σ => congrArg T (SingularSimplex.ext_toMap fun t => hE _)
    rw [← linearCombination_singularCochainMap_eq (R := ℂ), hpull]
    exact (linearCombination_singularChainTransport (R := ℂ) c.map k T b).symm.trans
      (key b (singularChainsIn_mono (S := c₀.map ⁻¹' (E' ⁻¹' W))
        (fun v hv => show c.toFun v ∈ W by rw [← hE v]; exact hv) k hb)
        (singularChainsIn_mono (S := c₀.map ⁻¹' (E' ⁻¹' (W \ S)))
        (fun v hv => show c.toFun v ∈ W \ S by rw [← hE v]; exact hv) _ hdb))
  rw [map_add, map_add, map_zsmul, hu0, hr0, hb0, add_zero, add_zero, smul_eq_zero] at e1
  rw [hval]
  exact e1.resolve_left hN

end OrbifoldChart

end StableMappingClass.Moduli
