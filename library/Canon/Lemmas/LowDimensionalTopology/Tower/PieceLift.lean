/-
Equivariant lifts from compatible lifts on a cover of a space.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.Topology.Homotopy.Basic

/-!
# Equivariant lifts

Let a space map into a hyperbolic manifold by `j`, with a map back whose composite with `j` is
homotopic to the identity.  Lifts of `j` to hyperbolic space on finitely many closed sets, with
values in a space acted on by the group that change along with these lifts, glue to one map of
hyperbolic space that commutes with the group: lift the homotopy and carry each point to the lift
of the set it lands in.

## Main results

* `LowDimensionalTopology.Tower.exists_equivariantLift`: the glued map.
-/

open Set Filter Topology Hyperbolic Hyperbolic.CompleteStructure

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- A map homotopic to the identity lifts to a map that commutes with the group. -/
theorem exists_lift_of_homotopic_id {f : C(X, X)} (hf : (ContinuousMap.id X).Homotopic f) :
    ∃ e : C(UpperHalfSpace, UpperHalfSpace),
      (∀ p, S.proj (e p) = f (S.proj p)) ∧ ∀ γ ∈ S.Γ, ∀ p, e (γ p) = γ (e p) := by
  obtain ⟨H⟩ := hf
  have hpc : Continuous S.proj := S.proj_isCoveringMap.continuous
  let K : C(unitInterval × UpperHalfSpace, X) :=
    ⟨fun x => H (x.1, S.proj x.2),
      H.continuous.comp (continuous_fst.prodMk (hpc.comp continuous_snd))⟩
  have hK0 : ∀ p, K (0, p) = S.proj (ContinuousMap.id UpperHalfSpace p) := fun p =>
    H.map_zero_left (S.proj p)
  set L := S.proj_isCoveringMap.liftHomotopy K (ContinuousMap.id _) hK0 with hL
  have hLK : ∀ x, S.proj (L x) = K x := fun x =>
    congrFun (S.proj_isCoveringMap.liftHomotopy_lifts K _ hK0) x
  have hL0 : ∀ p, L (0, p) = p := fun p => S.proj_isCoveringMap.liftHomotopy_zero K _ hK0 p
  refine ⟨L.comp ⟨fun p => (1, p), by fun_prop⟩, fun p => (hLK _).trans (H.map_one_left _),
    fun γ hγ p => ?_⟩
  have h : (fun t : unitInterval => L (t, γ p)) = fun t => γ (L (t, p)) := by
    refine S.proj_isCoveringMap.eq_of_comp_eq (L.continuous.comp (by fun_prop))
      (γ.continuous.comp (L.continuous.comp (by fun_prop))) (funext fun t => ?_) 0 ?_
    · show S.proj (L (t, γ p)) = S.proj (γ (L (t, p)))
      rw [hLK, S.proj_apply_of_mem hγ, hLK]
      show H (t, S.proj (γ p)) = H (t, S.proj p)
      rw [S.proj_apply_of_mem hγ]
    · show L (0, γ p) = γ (L (0, p))
      rw [hL0, hL0]
  exact congrFun h 1

/-- **The glued lift.**  Compatible lifts on a finite closed cover give a map of hyperbolic space
that commutes with the group, equal over each set of the cover to a translate of its map. -/
theorem exists_equivariantLift {P W : Type*} [TopologicalSpace P] [TopologicalSpace W]
    (act : S.Γ → W → W) {R : Set W} (hmem : ∀ g, MapsTo (act g) R R)
    (hmul : ∀ g g', ∀ w ∈ R, act (g * g') w = act g (act g' w))
    (hcont : ∀ g, ContinuousOn (act g) R) (j : C(P, X)) (i : C(X, P))
    (hji : (ContinuousMap.id X).Homotopic (j.comp i)) {ι : Type*} [Finite ι] {Q : ι → Set P}
    (hQ : ∀ a, IsClosed (Q a)) (hcov : ∀ x, ∃ a, x ∈ Q a) (σ : ∀ a, C(Q a, UpperHalfSpace))
    (hσ : ∀ a x, S.proj (σ a x) = j x.1) (ψ : ∀ a, C(Q a, W)) (hψ : ∀ a x, ψ a x ∈ R)
    (hglue : ∀ a b x (ha : x ∈ Q a) (hb : x ∈ Q b) (g : S.Γ),
      σ a ⟨x, ha⟩ = g.1 (σ b ⟨x, hb⟩) → ψ a ⟨x, ha⟩ = act g (ψ b ⟨x, hb⟩)) :
    ∃ L : C(UpperHalfSpace, W), (∀ p, L p ∈ R) ∧ (∀ (g : S.Γ) p, L (g.1 p) = act g (L p)) ∧
      ∀ p, ∃ a, ∃ h : i (S.proj p) ∈ Q a, ∃ g, L p = act g (ψ a ⟨_, h⟩) := by
  obtain ⟨e, he, heg⟩ := exists_lift_of_homotopic_id S hji
  have hpt : ∀ p a (h : i (S.proj p) ∈ Q a), ∃ g : S.Γ, e p = g.1 (σ a ⟨_, h⟩) := fun p a h => by
    obtain ⟨g, hg, hgp⟩ := S.proj_eq_iff_exists_mem.1 ((hσ a ⟨_, h⟩).trans (he p).symm)
    exact ⟨⟨g, hg⟩, hgp.symm⟩
  choose idx hidx using fun p => hcov (i (S.proj p))
  choose γ hγ using hpt
  let L : UpperHalfSpace → W := fun p => act (γ p _ (hidx p)) (ψ _ ⟨_, hidx p⟩)
  -- any set and any element over the point give the same value
  have hval : ∀ p a (h : i (S.proj p) ∈ Q a) (g : S.Γ), e p = g.1 (σ a ⟨_, h⟩) →
      L p = act g (ψ a ⟨_, h⟩) := fun p a h g hg => by
    set g' := γ p _ (hidx p)
    have hrel : σ a ⟨_, h⟩ = (g⁻¹ * g').1 (σ _ ⟨_, hidx p⟩) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, ← hγ p _ (hidx p), hg]
      exact (g.1.symm_apply_apply _).symm
    rw [hglue a _ _ h (hidx p) _ hrel, ← hmul _ _ _ (hψ _ _), mul_inv_cancel_left]
  have hpc : Continuous S.proj := S.proj_isCoveringMap.continuous
  have hLc : Continuous L := by
    have hcl : ∀ a, IsClosed {p | i (S.proj p) ∈ Q a} := fun a =>
      (hQ a).preimage (i.continuous.comp hpc)
    rw [← continuousOn_univ, ← iUnion_eq_univ_iff.2 fun p => hcov (i (S.proj p))]
    refine (locallyFinite_of_finite fun a => {p | i (S.proj p) ∈ Q a}).continuousOn_iUnion hcl
      fun a p₀ hp₀ => ?_
    obtain ⟨U, hU, hp₀U, hinj⟩ :=
      S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective (e p₀)
    set g₀ := γ p₀ a hp₀
    let f : {p | i (S.proj p) ∈ Q a} → UpperHalfSpace := fun p =>
      g₀.1 (σ a ⟨i (S.proj p.1), p.2⟩)
    have hf : Continuous f := g₀.1.continuous.comp ((σ a).continuous.comp
      (((i.continuous.comp hpc).comp continuous_subtype_val).subtype_mk _))
    have he' : Continuous fun p : {p | i (S.proj p) ∈ Q a} => e p.1 :=
      e.continuous.comp continuous_subtype_val
    have h1 : ∀ᶠ p in 𝓝 (⟨p₀, hp₀⟩ : {p | i (S.proj p) ∈ Q a}), e p.1 ∈ U :=
      he'.continuousAt.eventually_mem (hU.mem_nhds hp₀U)
    have h2 : ∀ᶠ p in 𝓝 (⟨p₀, hp₀⟩ : {p | i (S.proj p) ∈ Q a}), f p ∈ U :=
      hf.continuousAt.eventually_mem (hU.mem_nhds (by
        show g₀.1 _ ∈ U
        rw [← hγ p₀ a hp₀]
        exact hp₀U))
    have hloc : (fun p : {p | i (S.proj p) ∈ Q a} => L p.1) =ᶠ[𝓝 ⟨p₀, hp₀⟩]
        fun p => act g₀ (ψ a ⟨i (S.proj p.1), p.2⟩) := by
      refine (h1.and h2).mono fun p hp => hval p.1 a p.2 g₀ (hinj hp.1 hp.2 ?_)
      show S.proj (e p.1) = S.proj (g₀.1 _)
      rw [he, S.proj_apply_of_mem g₀.2, hσ]
      rfl
    rw [continuousWithinAt_iff_continuousAt_domRestrict L hp₀]
    refine ContinuousAt.congr ?_ hloc.symm
    exact ((hcont g₀).comp_continuous ((ψ a).continuous.comp
      (((i.continuous.comp hpc).comp continuous_subtype_val).subtype_mk _))
      fun p => hψ a _).continuousAt
  refine ⟨⟨L, hLc⟩, fun p => hmem _ (hψ _ _), fun g p => ?_,
    fun p => ⟨_, hidx p, _, hval p _ (hidx p) _ (hγ p _ (hidx p))⟩⟩
  have hix : i (S.proj (g.1 p)) = i (S.proj p) := congrArg i (S.proj_apply_of_mem g.2 p)
  have h' : i (S.proj (g.1 p)) ∈ Q (idx p) := hix ▸ hidx p
  have hsub : (⟨_, h'⟩ : Q (idx p)) = ⟨_, hidx p⟩ := Subtype.ext hix
  show L (g.1 p) = act g (L p)
  rw [hval (g.1 p) _ h' (g * γ p _ (hidx p)) ?_, hmul _ _ _ (hψ _ _), hsub]
  rw [hsub, Subgroup.coe_mul, IsometryEquiv.mul_apply, ← hγ p _ (hidx p), heg g.1 g.2]

end LowDimensionalTopology.Tower

end
