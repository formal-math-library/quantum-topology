/-
Finiteness of the cohomology of a compact orbifold.
-/
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

/-!
# Finiteness of the cohomology of a compact orbifold

Rational duality identifies the cohomology in each of two complementary degrees with the whole
dual of that in the other, so both are isomorphic to their double duals and are finite
dimensional.  Hence finitely many integral cycles detect the rational classes, and with them the
complex classes, as these are detected by the rational functionals of their values.  Above the top
degree every class vanishes.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.eq_zero_of_degree_lt`: vanishing above the top
  degree.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.finiteDimensional_cohomology`: finiteness.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- A finite dimensional space of functions is detected at finitely many points. -/
theorem exists_finset_forall_eq_zero {K W : Type*} [Field K] (V : Submodule K (W → K))
    [FiniteDimensional K V] :
    ∃ s : Finset W, ∀ v ∈ V, (∀ w ∈ s, v w = 0) → v = 0 := by
  classical
  induction hn : Module.finrank K V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  by_cases hV : V = ⊥
  · exact ⟨∅, fun v hv _ => (Submodule.mem_bot K).1 (hV ▸ hv)⟩
  obtain ⟨v, hv, hv0⟩ := V.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hv0
  let V' := V ⊓ LinearMap.ker (LinearMap.proj w : (W → K) →ₗ[K] K)
  have hlt : Module.finrank K V' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_left fun h => hw ((h.symm ▸ hv : v ∈ V').2))
  obtain ⟨s, hs⟩ := ih _ hlt V' rfl
  exact ⟨insert w s, fun x hx h => hs x ⟨hx, h w (Finset.mem_insert_self w s)⟩
    fun y hy => h y (Finset.mem_insert_of_mem hy)⟩

/-- Two vector spaces each isomorphic to the dual of the other are finite dimensional. -/
theorem finiteDimensional_of_equiv_dual {K V W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] Module.Dual K W) (e' : W ≃ₗ[K] Module.Dual K V) :
    FiniteDimensional K V := by
  refine Module.rank_lt_aleph0_iff.1 (lt_of_not_ge fun h => ?_)
  have h1 : Module.rank K V < Module.rank K (Module.Dual K V) := rank_lt_rank_dual h
  rw [← e'.rank_eq] at h1
  have h2 := rank_lt_rank_dual (h.trans h1.le)
  rw [← e.rank_eq] at h2
  exact absurd h1 h2.not_gt

section Rational

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The rational cocycles of compact support modulo their coboundaries, for the whole space. -/
abbrev rationalClasses (X : Type) [TopologicalSpace X] (q : ℕ) : Type :=
  compactSupportCocycles (univ : Set X) q ⧸
    (compactSupportCoboundaries (univ : Set X) q).submoduleOf (compactSupportCocycles univ q)

/-- A cocycle with compact support is a cocycle on the whole space. -/
theorem mem_cocyclesOn_univ {q : ℕ} {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles (univ : Set X) q) : φ ∈ cocyclesOn univ q :=
  mem_cocyclesOn.2 fun σ _ => congrFun (mem_compactSupportCocycles.1 hφ).2 σ

/-- A coboundary with compact support is a coboundary on the whole space. -/
theorem mem_coboundariesOn_univ {q : ℕ} {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCoboundaries (univ : Set X) q) : φ ∈ coboundariesOn univ q := by
  cases q with
  | zero =>
    rw [mem_compactSupportCoboundaries_zero.1 hφ]
    exact Submodule.zero_mem _
  | succ i =>
    obtain ⟨β, -, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
    exact mem_coboundariesOn_succ.2 ⟨β, fun σ _ => by rw [Pi.sub_apply, sub_self]⟩

variable [CompactSpace X]

/-- On a compact space every cochain has compact support in the whole space. -/
theorem mem_compactSupportCochains_univ {q : ℕ} (φ : singularCochain X ℚ q) :
    φ ∈ compactSupportCochains (univ : Set X) q :=
  ⟨univ, isCompact_univ, Subset.rfl, fun _ h => absurd (mem_univ _) (h (Classical.arbitrary _))⟩

/-- On a compact space the cocycles on the whole space have compact support. -/
theorem mem_compactSupportCocycles_univ {q : ℕ} {φ : singularCochain X ℚ q}
    (hφ : φ ∈ cocyclesOn univ q) : φ ∈ compactSupportCocycles (univ : Set X) q :=
  mem_compactSupportCocycles.2 ⟨mem_compactSupportCochains_univ φ,
    funext fun σ => mem_cocyclesOn.1 hφ σ fun _ => mem_univ _⟩

/-- On a compact space the coboundaries on the whole space have compact support. -/
theorem mem_compactSupportCoboundaries_univ {q : ℕ} {φ : singularCochain X ℚ q}
    (hφ : φ ∈ coboundariesOn univ q) : φ ∈ compactSupportCoboundaries (univ : Set X) q := by
  cases q with
  | zero =>
    exact mem_compactSupportCoboundaries_zero.2
      (funext fun σ => mem_coboundariesOn_zero.1 hφ σ fun _ => mem_univ _)
  | succ i =>
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hφ
    exact mem_compactSupportCoboundaries_succ.2 ⟨β, mem_compactSupportCochains_univ β,
      funext fun σ => (sub_eq_zero.1 (hβ σ fun _ => mem_univ _)).symm⟩

variable [T2Space X] {z : singularChain X n}

/-- The value on the cycle of the cup products of rational cocycles. -/
def cocycleValue (z : singularChain X n) (j q : ℕ) :
    compactSupportCocycles (univ : Set X) j →ₗ[ℚ]
      compactSupportCocycles (univ : Set X) q →ₗ[ℚ] ℚ :=
  ((cochainCupAux (LinearMap.mul ℚ ℚ) j q n).compr₂ (cochainEval ℚ ℚ z)).compl₁₂
    (compactSupportCocycles (univ : Set X) j).subtype
    (compactSupportCocycles (univ : Set X) q).subtype

/-- The value on the cycle is the pairing on the whole space. -/
theorem cocycleValue_eq (hz : singularChainBoundary X n z = 0) {j q : ℕ} (hjq : j + q = n)
    (ψ : compactSupportCocycles (univ : Set X) j) (φ : compactSupportCocycles (univ : Set X) q) :
    cocycleValue z j q ψ φ = cyclePairing z univ ψ.1 φ.1 :=
  (cyclePairing_univ hz hjq (mem_singularCocycles_iff.2 (mem_compactSupportCocycles.1 ψ.2).2)
    (mem_singularCocycles_iff.2 (mem_compactSupportCocycles.1 φ.2).2)).symm

/-- **Duality on the whole space makes each group the dual of the complementary one.** -/
theorem nonempty_equiv_dual_rationalClasses (hz : singularChainBoundary X n z = 0)
    (h : IsCycleDualityOn z (univ : Set X)) {j q : ℕ} (hjq : j + q = n) :
    Nonempty (rationalClasses X j ≃ₗ[ℚ] Module.Dual ℚ (rationalClasses X q)) := by
  have hr : (compactSupportCoboundaries univ q).submoduleOf _ ≤
      LinearMap.ker (cocycleValue z j q).flip := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ => (cocycleValue_eq hz hjq ψ φ).trans
      (cyclePairing_eq_zero_of_mem_compactSupportCoboundaries hz isOpen_univ hjq
        (mem_cocyclesOn_univ ψ.2) hφ))
  let T : compactSupportCocycles (univ : Set X) j →ₗ[ℚ] Module.Dual ℚ (rationalClasses X q) :=
    (Submodule.liftQ _ (cocycleValue z j q).flip hr).flip
  have hT : ∀ ψ φ, T ψ (Submodule.Quotient.mk φ) = cyclePairing z univ ψ.1 φ.1 :=
    cocycleValue_eq hz hjq
  have hker : LinearMap.ker T = (compactSupportCoboundaries univ j).submoduleOf _ := by
    refine le_antisymm (fun ψ hψ => mem_compactSupportCoboundaries_univ
      (h.mem_coboundariesOn (mem_cocyclesOn_univ ψ.2) fun q' hq' φ hφ => ?_)) fun ψ hψ => ?_
    · obtain rfl : q' = q := by omega
      exact (hT ψ ⟨φ, hφ⟩).symm.trans (LinearMap.congr_fun (LinearMap.mem_ker.1 hψ) _)
    · refine LinearMap.mem_ker.2 (LinearMap.ext fun c => ?_)
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact (hT ψ φ).trans (cyclePairing_eq_zero_of_mem_coboundariesOn hz isOpen_univ hjq
        (mem_coboundariesOn_univ hψ) φ.2)
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 fun e => by
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (e.comp (Submodule.mkQ _))
    have hl' : ∀ φ : compactSupportCocycles (univ : Set X) q,
        l φ = e (Submodule.Quotient.mk φ) := fun φ => LinearMap.congr_fun hl φ
    have hle : compactSupportCoboundaries univ q ≤ LinearMap.ker l := fun φ hφ =>
      LinearMap.mem_ker.2 (((hl' ⟨φ, compactSupportCoboundaries_le_compactSupportCocycles univ q
        hφ⟩).trans (congrArg e ((Submodule.Quotient.mk_eq_zero _).2 hφ))).trans (map_zero e))
    obtain ⟨ψ, hψ, hψl⟩ := h.exists_cyclePairing_eq hjq l hle
    refine ⟨⟨ψ, mem_compactSupportCocycles_univ hψ⟩, LinearMap.ext fun c => ?_⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [hT, hψl φ.1 φ.2, hl']
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (T.quotKerEquivRange.trans (LinearEquiv.ofTop _ hrange))⟩

/-- The rational classes of a compact space with duality are finite dimensional. -/
theorem finiteDimensional_rationalClasses (hz : singularChainBoundary X n z = 0)
    (h : IsCycleDualityOn z (univ : Set X)) (j : ℕ) :
    FiniteDimensional ℚ (rationalClasses X j) := by
  rcases lt_or_ge n j with hj | hj
  · have : Subsingleton (rationalClasses X j) :=
      Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun φ _ =>
        h.compactSupportCocycles_le j hj φ.2)
    infer_instance
  · obtain ⟨e⟩ := nonempty_equiv_dual_rationalClasses hz h (j := j) (q := n - j) (by omega)
    obtain ⟨e'⟩ := nonempty_equiv_dual_rationalClasses hz h (j := n - j) (q := j) (by omega)
    exact finiteDimensional_of_equiv_dual e e'

/-- **Finitely many cycles detect the complex classes**, and none is needed above the degree of
the cycle. -/
theorem exists_finset_cycles_detecting (hz : singularChainBoundary X n z = 0)
    (h : IsCycleDualityOn z (univ : Set X)) (j : ℕ) :
    ∃ s : Finset {w : singularChain X j // singularChainBoundary X j w = 0}, (n < j → s = ∅) ∧
      ∀ γ ∈ singularCocyclesB ℂ X ℂ j, (∀ w ∈ s, Finsupp.linearCombination ℤ γ w.1 = 0) →
        γ ∈ singularCoboundariesB ℂ X ℂ j := by
  classical
  let W := {w : singularChain X j // singularChainBoundary X j w = 0}
  let E : compactSupportCocycles (univ : Set X) j →ₗ[ℚ] (W → ℚ) :=
    LinearMap.pi fun w => (cochainEval ℚ ℚ w.1).comp (Submodule.subtype _)
  have hE : (compactSupportCoboundaries univ j).submoduleOf _ ≤ LinearMap.ker E :=
    fun φ hφ => LinearMap.mem_ker.2 (funext fun w => linearCombination_eq_zero_of_mem_coboundariesOn
      (mem_coboundariesOn_univ hφ) ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) w.2)
  have := finiteDimensional_rationalClasses hz h j
  have hfin : FiniteDimensional ℚ (LinearMap.range E) := by
    rw [← Submodule.range_liftQ _ E hE]
    infer_instance
  obtain ⟨s, hs⟩ := exists_finset_forall_eq_zero (LinearMap.range E)
  refine ⟨if n < j then ∅ else s, fun hj => if_pos hj,
    fun γ hγ hzero => mem_singularCoboundariesB_of_forall fun w hw => ?_⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  have hfγ : f ∘ γ ∈ compactSupportCocycles (univ : Set X) j :=
    mem_compactSupportCocycles.2 ⟨mem_compactSupportCochains_univ _, by
      rw [singularCoboundary_comp_linearMap, mem_singularCocycles_iff.1 hγ]
      exact funext fun _ => map_zero f⟩
  rw [← linearCombination_comp_linearMap]
  split_ifs at hzero with hj
  · exact congrFun (LinearMap.mem_ker.1 (hE (show (⟨_, hfγ⟩ : compactSupportCocycles univ j) ∈ _
      from h.compactSupportCocycles_le j hj hfγ))) ⟨w, hw⟩
  · exact congrFun (hs _ (LinearMap.mem_range_self E ⟨_, hfγ⟩) fun w hw =>
      (linearCombination_comp_linearMap f γ w.1).trans (by rw [hzero w hw, map_zero])) ⟨w, hw⟩

end Rational

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] {d : ℕ}
  {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- Finitely many cycles of a compact orbifold detect its classes, in any universe. -/
theorem IsOrbifoldAtlas.exists_finset_cycles_detecting (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) (j : ℕ) :
    ∃ s : Finset {w : singularChain X j // singularChainBoundary X j w = 0},
      (2 * d < j → s = ∅) ∧
      ∀ γ ∈ singularCocyclesB ℂ X ℂ j, (∀ w ∈ s, Finsupp.linearCombination ℤ γ w.1 = 0) →
        γ ∈ singularCoboundariesB ℂ X ℂ j := by
  classical
  have := h.small
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  have : T2Space (Shrink.{0} X) := e.t2Space
  have : CompactSpace (Shrink.{0} X) := e.compactSpace
  let E : C(X, Shrink.{0} X) := e
  let E' : C(Shrink.{0} X, X) := e.symm
  have hE'E : ∀ x, E' (E x) = x := e.symm_apply_apply
  have h₀ := h.mapHomeomorph e
  obtain ⟨z, L, hL, hz, hc⟩ := h₀.exists_fundamentalCycle
  obtain ⟨s, hs0, hs⟩ := Moduli.exists_finset_cycles_detecting hz
    (h₀.isCycleDualityOn hd hL hz hc isOpen_univ) j
  refine ⟨s.image fun w => ⟨singularChainTransport E' j w.1,
    singularChainBoundary_transport_eq_zero E' w.2⟩,
    fun hj => by rw [hs0 hj, Finset.image_empty], fun γ hγ hzero => ?_⟩
  refine mem_singularCoboundariesB_of_forall fun w hw => ?_
  have h1 := hs _ (singularCochainTransport_mem_singularCocyclesB E' hγ) fun v hv => by
    rw [← linearCombination_singularChainTransport]
    exact hzero _ (Finset.mem_image_of_mem _ hv)
  rw [← singularChainTransport_leftInverse hE'E j w,
    linearCombination_singularChainTransport (R := ℂ)]
  exact linearCombination_eq_zero_of_mem_singularCoboundariesB h1
    (singularChainBoundary_transport_eq_zero E hw)

/-- **The classes above the top degree vanish.** -/
theorem IsOrbifoldAtlas.eq_zero_of_degree_lt (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {k : ℕ} (hk : 2 * d < k) (a : singularCohomologyB ℂ X ℂ k) : a = 0 := by
  obtain ⟨γ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨s, hs0, hs⟩ := h.exists_finset_cycles_detecting hd k
  refine (Submodule.Quotient.mk_eq_zero _).2 (hs _ γ.2 fun w hw => ?_)
  rw [hs0 hk] at hw
  exact absurd hw (Finset.notMem_empty w)

/-- **The cohomology of a compact orbifold is finite dimensional.** -/
theorem IsOrbifoldAtlas.finiteDimensional_cohomology (h : IsOrbifoldAtlas weight chart)
    (hd : d ≠ 0) (j : ℕ) : FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ j) := by
  obtain ⟨s, -, hs⟩ := h.exists_finset_cycles_detecting hd j
  let E : singularCocyclesB ℂ X ℂ j →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun w => (cochainEval ℂ ℂ w.1.1).comp (Submodule.subtype _)
  have hker : (singularCoboundariesB ℂ X ℂ j).submoduleOf (singularCocyclesB ℂ X ℂ j) =
      LinearMap.ker E :=
    le_antisymm (fun γ hγ => LinearMap.mem_ker.2 (funext fun w =>
        linearCombination_eq_zero_of_mem_singularCoboundariesB hγ w.1.2))
      fun γ hγ => hs _ γ.2 fun w hw => congrFun (LinearMap.mem_ker.1 hγ) ⟨w, hw⟩
  exact ((Submodule.quotEquivOfEq _ _ hker).trans E.quotKerEquivRange).symm.finiteDimensional

end StableMappingClass.Moduli
