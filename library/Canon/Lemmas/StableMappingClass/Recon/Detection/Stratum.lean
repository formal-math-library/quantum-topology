/-
A class vanishing off a stratum and on a cover of the stratum vanishes.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.PointGerm

/-!
# One stratum

Let `τ` be a cocycle of even degree on an open set `V` of a space, pure at the points of a
stratum `V ∩ S` covered by a space `P` with a finite group transitive on the fibres, and suppose
that the product with its pull-back is injective on the cohomology of `P` in the complementary
degree.  A cocycle of `V` which is exact off the stratum and on `P` is then exact on `V`.

Near each compact subset of the stratum the cocycle is the product of `τ` with a cocycle, unique
there; the pull-backs of these to `P` agree on cycles, so give one class of `P`, whose product
with the pull-back of `τ` is that of the cocycle, hence zero.

## Main results

* `StableMappingClass.Recon.exists_cochain_factor`: division by the class of the stratum.
* `StableMappingClass.Recon.killsRelCycles_of_stratum`: the step.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] {P : Type v} [TopologicalSpace P]

/-- A chain lies over a compact subset of the image, inside each set over which it lies. -/
theorem exists_compact_image (f : C(P, X)) {k : ℕ} (z : singularChain P k) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ range f ∧ z ∈ singularChainsIn P (f ⁻¹' K) k ∧
      ∀ W : Set X, z ∈ singularChainsIn P (f ⁻¹' W) k → K ⊆ W := by
  refine ⟨⋃ σ ∈ z.support, f '' range (SingularSimplex.toMap σ),
    z.support.finite_toSet.isCompact_biUnion fun σ _ =>
      (isCompact_range (SingularSimplex.toMap σ).continuous).image f.continuous, ?_,
    (mem_singularChainsIn_iff z).2 fun σ hσ t => mem_iUnion₂.2 ⟨σ, hσ, _, ⟨t, rfl⟩, rfl⟩,
    fun W hW => ?_⟩
  · exact iUnion₂_subset fun σ _ => image_subset_range _ _
  · refine iUnion₂_subset fun σ hσ => ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact (mem_singularChainsIn_iff z).1 hW σ hσ t

/-- A cycle of `W` has its boundary in every part of `W`. -/
theorem boundary_mem_of_eq_zero {k : ℕ} {z : singularChain X k}
    (hz : singularChainBoundary X k z = 0) (B : Set X) :
    singularChainBoundary X k z ∈ singularChainsIn X B (k - 1) := by
  rw [hz]
  exact Submodule.zero_mem _

/-- A cochain killing the cycles of a set takes the value zero on a cycle of another space lying
over it. -/
theorem value_transport_eq_zero (f : C(P, X)) {k : ℕ} {c : singularCochain X ℂ k} {W S : Set X}
    (hc : KillsRelCycles S W c) {z : singularChain P k}
    (hz : z ∈ singularChainsIn P (f ⁻¹' W) k) (hdz : singularChainBoundary P k z = 0) :
    Finsupp.linearCombination ℤ (singularCochainTransport ℂ f k c) z = 0 := by
  rw [← linearCombination_singularChainTransport (R := ℂ)]
  exact hc _ (singularChainTransport_mem (fun y hy => hy) hz)
    (boundary_mem_of_eq_zero (singularChainBoundary_transport_eq_zero f hdz) _)

/-- The sum of two null cochains is null. -/
theorem killsRelCycles_of_sub {S W : Set X} {k : ℕ} {T T' : singularCochain X ℂ k}
    (h : KillsRelCycles S W (T - T')) (h' : KillsRelCycles S W T') : KillsRelCycles S W T :=
  fun z hz hdz => by
    have := h z hz hdz
    rwa [linearCombination_sub_cochain, h' z hz hdz, sub_zero] at this

/-- A cocycle exact off `S` differs by a coboundary from one vanishing off `S`. -/
theorem exists_relCocycle_of_killsRelCycles {S V : Set X} {k : ℕ} {y : singularCochain X ℂ k}
    (hy : IsRelCocycleOn univ V y) (h : KillsRelCycles univ (V \ S) y) :
    ∃ Y : singularCochain X ℂ k, IsRelCocycleOn S V Y ∧ ∀ z : singularChain X k,
      singularChainBoundary X k z = 0 →
        Finsupp.linearCombination ℤ Y z = Finsupp.linearCombination ℤ y z := by
  rcases k with _ | i
  · exact ⟨y, ⟨h.isVanishingOn_zero, hy.2⟩, fun _ _ => rfl⟩
  obtain ⟨β, -, hβ⟩ := h.exists_primitive
  refine ⟨y - singularCoboundary ℂ X ℂ i β, ⟨hβ, ?_⟩, fun z hz => ?_⟩
  · rw [map_sub, singularCoboundary_singularCoboundary, sub_zero]
    exact hy.2
  · rw [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq (R := ℂ), hz,
      map_zero, sub_zero]

/-- A cycle of `W` relative to the empty set is a cycle. -/
theorem eq_zero_of_mem_sdiff_univ {W : Set X} {k : ℕ} {z : singularChain X k}
    (hz : z ∈ singularChainsIn X (W \ univ) k) : z = 0 :=
  eq_zero_of_mem_singularChainsIn_of_disjoint
    (disjoint_left.2 fun x hx _ => hx.2 (mem_univ x)) hz hz

/-- Cocycles near the compact subsets of the image, agreeing on cycles, have one class above. -/
theorem exists_cochain_of_local (π : C(P, X)) {j : ℕ}
    (W : Set X → singularCochain X ℂ j → Prop)
    (hcov : ∀ L, IsCompact L → L ⊆ range π → ∃ N c, L ⊆ N ∧ W N c)
    (hcoc : ∀ N c, W N c → IsVanishingOn (singularCoboundary ℂ X ℂ j c) N)
    (hagree : ∀ N c N' c', W N c → W N' c' → ∀ z : singularChain P j,
      z ∈ singularChainsIn P (π ⁻¹' N) j → z ∈ singularChainsIn P (π ⁻¹' N') j →
      singularChainBoundary P j z = 0 →
      Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j c) z =
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j c') z) :
    ∃ a : singularCochain P ℂ j, singularCoboundary ℂ P ℂ j a = 0 ∧ ∀ N c, W N c →
      KillsRelCycles univ (π ⁻¹' N) (a - singularCochainTransport ℂ π j c) := by
  have hwit : ∀ z : singularChain P j, ∃ N c, z ∈ singularChainsIn P (π ⁻¹' N) j ∧
      W N c := fun z => by
    obtain ⟨L, hL, hLT, hzL, -⟩ := exists_compact_image π z
    obtain ⟨N, c, hLN, h⟩ := hcov L hL hLT
    exact ⟨N, c, singularChainsIn_mono (preimage_mono hLN) _ hzL, h⟩
  choose Nz cz hzN hwitz using hwit
  let cyc : Submodule ℤ (singularChain P j) := LinearMap.ker (singularChainBoundary P j)
  have hf : ∀ {N c}, W N c → ∀ z : cyc, (z : singularChain P j) ∈
      singularChainsIn P (π ⁻¹' N) j →
      Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j (cz z)) z.1 =
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j c) z.1 :=
    fun {N c} h z hz => hagree _ _ _ _ (hwitz z) h z (hzN z) hz z.2
  let f : cyc →ₗ[ℤ] ℂ := (AddMonoidHom.mk' (fun z : cyc =>
    Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j (cz z)) z.1) fun z z' => by
      obtain ⟨L, hL, hLT, hzL, -⟩ := exists_compact_image π (z : singularChain P j)
      obtain ⟨L', hL', hLT', hzL', -⟩ := exists_compact_image π (z' : singularChain P j)
      obtain ⟨N, c, hLN, h⟩ := hcov (L ∪ L') (hL.union hL') (union_subset hLT hLT')
      have hz := singularChainsIn_mono (preimage_mono (subset_union_left.trans hLN)) _ hzL
      have hz' := singularChainsIn_mono (preimage_mono (subset_union_right.trans hLN)) _ hzL'
      rw [hf h _ (Submodule.add_mem _ hz hz'), hf h z hz, hf h z' hz']
      exact map_add _ _ _).toIntLinearMap
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℂ) cyc.subtype f
    (by rw [Submodule.ker_subtype]; exact bot_le)
  set a := cochainOfLinearMap e
  have ha : ∀ {N c}, W N c → ∀ z : singularChain P j,
      z ∈ singularChainsIn P (π ⁻¹' N) j → singularChainBoundary P j z = 0 →
      Finsupp.linearCombination ℤ a z =
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j c) z := fun {N c} h z hz hdz =>
    (linearCombination_cochainOfLinearMap e z).trans
      ((LinearMap.congr_fun he ⟨z, hdz⟩).trans (hf h ⟨z, hdz⟩ hz))
  have hda : singularCoboundary ℂ P ℂ j a = 0 := funext fun σ => by
    obtain ⟨L, hL, hLT, hσL, -⟩ := exists_compact_image π (Finsupp.single σ (1 : ℤ))
    obtain ⟨N, c, hLN, h⟩ := hcov L hL hLT
    have hσN := singularChainsIn_mono (preimage_mono hLN) _ hσL
    have hb : singularChainBoundary P (j + 1) (Finsupp.single σ (1 : ℤ)) ∈
        singularChainsIn P (π ⁻¹' N) (j + 1 - 1) := singularChainBoundary_mem_singularChainsIn hσN
    rw [singularCoboundary_apply_eq_linearCombination (R := ℂ),
      ha h _ hb
        (singularChainBoundary_singularChainBoundary_succ j _),
      ← linearCombination_singularCoboundary_eq (R := ℂ),
      ← singularCochainTransport_singularCoboundary]
    exact IsVanishingOn.linearCombination_eq_zero (isVanishingOn_transport π (hcoc N c h)) hσN
  refine ⟨a, hda, fun N c h z hz hdz => ?_⟩
  rw [linearCombination_sub_cochain, ha h z hz (eq_zero_of_mem_sdiff_univ hdz), sub_self]

/-- Near each compact subset of the stratum a cocycle of degree at least that of `τ` is the
product of `τ` with a cocycle, and the pull-backs of these have one class on `P`. -/
theorem exists_cochain_factor [T2Space X] {π : C(P, X)} {V S : Set X} {s : ℕ}
    {τ : singularCochain X ℂ s} (hV : IsOpen V) (hS : IsClosed S) (hTV : range π ⊆ V)
    (hX : ∀ x ∈ range π, IsAcyclicAt x) (hs : Even s) (hτ : IsRelCocycleOn S V τ)
    (hpure : ∀ x ∈ range π, (GermTarget.ofSupport S hS).IsPureAt τ x) {j : ℕ}
    {Y : singularCochain X ℂ (s + j)} (hY : IsRelCocycleOn S V Y) :
    ∃ a : singularCochain P ℂ j, singularCoboundary ℂ P ℂ j a = 0 ∧
      (∀ z : singularChain P (s + j), singularChainBoundary P (s + j) z = 0 →
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ π (s + j) Y) z =
          Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j)
            (singularCochainTransport ℂ π s τ) a) z) ∧
      ∀ K, IsCompact K → K ⊆ range π → ∃ (N : Set X) (c : singularCochain X ℂ j), IsOpen N ∧
        K ⊆ N ∧ N ⊆ V ∧ IsRelCocycleOn univ N c ∧
        KillsRelCycles S N (Y - cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ c) ∧
        KillsRelCycles univ (π ⁻¹' N) (a - singularCochainTransport ℂ π j c) := by
  let Φ : GermMap (GermTarget.ofSupport S hS) s V :=
    GermMap.cupPull (GermTarget.ofSupport S hS) hs τ hτ fun _ _ => rfl
  have hbij : ∀ i L, IsCompact L → L ⊆ range π → Φ.IsInjectiveAt L i ∧ Φ.IsSurjectiveAt L i :=
    fun i => Φ.isBijectiveAt_of_forall_singleton (fun x hx l hl => (hpure x hx).isNullAt hl)
      fun x hx l _ => GermMap.cupPull_isBijectiveAt_singleton hs hτ _ (hX x hx) (hpure x hx) l
  have hΦ : ∀ c, Φ.toFun j c = cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ c := fun c =>
    congrArg (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ) (singularCochainTransport_id j c)
  -- the cocycles of which `Y` is the product with `τ`
  let IsWitness : Set X → singularCochain X ℂ j → Prop := fun N c =>
    IsOpen N ∧ N ⊆ V ∧ IsRelCocycleOn univ N c ∧ KillsRelCycles S N (Y - Φ.toFun j c)
  have hexists : ∀ L, IsCompact L → L ⊆ range π → ∃ N c, L ⊆ N ∧ IsWitness N c := by
    intro L hL hLT
    obtain ⟨N, c, hN, hLN, hNV, hc, hnull⟩ :=
      (hbij j L hL hLT).2 V hV (hLT.trans hTV) Subset.rfl Y ⟨rfl, hY⟩
    exact ⟨N, c, hLN, hN, hNV, hc, hnull⟩
  -- their pull-backs agree on cycles
  have hunique : ∀ {N c N' c'}, IsWitness N c → IsWitness N' c' → ∀ z : singularChain P j,
      z ∈ singularChainsIn P (π ⁻¹' N) j → z ∈ singularChainsIn P (π ⁻¹' N') j →
      singularChainBoundary P j z = 0 →
      Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j c) z =
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ π j c') z := by
    intro N c N' c' ⟨hN, hNV, hc, h⟩ ⟨hN', _, hc', h'⟩ z hz hz' hdz
    obtain ⟨L, hL, hLT, hzL, hmin⟩ := exists_compact_image π z
    have hnull : (GermTarget.ofSupport S hS).IsNull (N ∩ N') (Φ.toFun j (c - c')) := by
      rw [map_sub, ← sub_sub_sub_cancel_left (c := Y)]
      exact killsRelCycles_sub (KillsRelCycles.mono h' inter_subset_right)
        (KillsRelCycles.mono h inter_subset_left)
    obtain ⟨M, -, hLM, -, hk⟩ := (hbij j L hL hLT).1 (N ∩ N') (hN.inter hN')
      (subset_inter (hmin N hz) (hmin N' hz')) (inter_subset_left.trans hNV) (c - c')
      (isRelCocycleOn_univ_iff.2 (by
        rw [map_sub]
        exact (hc.2.mono inter_subset_left).sub (hc'.2.mono inter_subset_right))) hnull
    have := value_transport_eq_zero π hk
      (singularChainsIn_mono (preimage_mono hLM) _ hzL) hdz
    rwa [map_sub, linearCombination_sub_cochain, sub_eq_zero] at this
  obtain ⟨a, hda, hdiff⟩ := exists_cochain_of_local π IsWitness hexists (fun N c h => h.2.2.1.2)
    fun N c N' c' h h' => hunique h h'
  refine ⟨a, hda, fun z hdz => ?_, fun K hK hKT => ?_⟩
  · obtain ⟨L, hL, hLT, hzL, -⟩ := exists_compact_image π z
    obtain ⟨N, c, hLN, h⟩ := hexists L hL hLT
    have hz := singularChainsIn_mono (preimage_mono hLN) _ hzL
    have hτP : IsRelCocycleOn univ (π ⁻¹' N) (singularCochainTransport ℂ π s τ) :=
      isRelCocycleOn_univ_iff.2 (by
        rw [← singularCochainTransport_singularCoboundary]
        exact (isVanishingOn_transport π (hτ.2.mono h.2.1)))
    have h1 := killsRelCycles_cup_right hs isClosed_univ hτP (hdiff N c h) z hz
      (boundary_mem_of_eq_zero hdz _)
    have h2 := value_transport_eq_zero π h.2.2.2 hz hdz
    rw [map_sub, linearCombination_sub_cochain, hΦ, singularCochainTransport_cochainCupAux,
      sub_eq_zero] at h2
    rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h1
    rw [h2, h1]
  · obtain ⟨N, c, hKN, h⟩ := hexists K hK hKT
    exact ⟨N, c, h.1, hKN, h.2.1, h.2.2.1, hΦ c ▸ h.2.2.2, hdiff N c h⟩

variable [T2Space X] [T2Space P] {A : Type*} [Group A] [Fintype A] [MulAction A P]
  [ContinuousConstSMul A P] {π : C(P, X)} {V S : Set X} {s : ℕ}
  {τ : singularCochain X ℂ s}

/-- A cocycle whose pull-back is null over a compact subset of the image is null near it. -/
theorem exists_nhd_killsCycles_of_pullback (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y')
    (hproper : ∀ x ∈ range π, ∀ U : Set P, IsOpen U → π ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U)
    (hX : ∀ x ∈ range π, IsAcyclicAt x) (hP : ∀ y : P, IsAcyclicAt y) {j : ℕ} {K N : Set X}
    (hK : IsCompact K) (hKT : K ⊆ range π) (hN : IsOpen N) (hKN : K ⊆ N) (hNV : N ⊆ V)
    {c : singularCochain X ℂ j} (hc : IsRelCocycleOn univ N c)
    (hc0 : KillsRelCycles univ (π ⁻¹' N) (singularCochainTransport ℂ π j c)) :
    ∃ N', IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' c := by
  have hone : IsRelCocycleOn univ (π ⁻¹' V) (fun _ => (1 : ℂ) : singularCochain P ℂ 0) :=
    isRelCocycleOn_univ_iff.2 fun σ _ => by
      rw [singularCoboundary_apply, Fin.sum_univ_two]
      simp
  have havg : ∀ i w, GermTarget.groupAverage A (0 + i)
      (cochainCupAux (LinearMap.mul ℂ ℂ) 0 i (0 + i) (fun _ => (1 : ℂ) : singularCochain P ℂ 0)
        (singularCochainTransport ℂ π i w)) =
      cochainCupAux (LinearMap.mul ℂ ℂ) 0 i (0 + i) (fun _ => (1 : ℂ) : singularCochain P ℂ 0)
        (singularCochainTransport ℂ π i w) := fun i w => by
    refine GermTarget.groupAverage_eq_self A fun b => ?_
    rw [singularCochainTransport_cochainCupAux, singularCochainTransport_comp,
      show π.comp (translateMap A b) = π from ContinuousMap.ext (hπA b)]
    rfl
  let D₂ := GermTarget.ofGroup A π hπA univ isClosed_univ fun _ _ _ => mem_univ _
  let Ψ : GermMap D₂ 0 V := GermMap.cupPull D₂ Even.zero _ hone havg
  have hbij₂ : Ψ.IsInjectiveAt K j ∧ Ψ.IsSurjectiveAt K j :=
    Ψ.isBijectiveAt_of_forall_singleton (T := range π) (fun x _ l hl => absurd hl l.not_lt_zero)
      (fun x hx l _ => GermMap.cupPull_isBijectiveAt_singleton Even.zero hone havg (hX x hx)
        (GermTarget.isPureAt_ofGroup A π hπA hfib hP hx (hproper x hx)) l) K hK hKT
  have hnull : D₂.IsNull N (Ψ.toFun j c) := killsRelCycles_cup_right Even.zero isClosed_univ
    (hone.mono (preimage_mono hNV)) hc0
  exact hbij₂.1 N hN hKN hNV c hc hnull

/-- Near a compact subset of the stratum a relative cocycle of degree at least that of `τ` with
exact pull-back is null. -/
theorem exists_nhd_killsRelCycles (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y') (hV : IsOpen V) (hS : IsClosed S)
    (hTV : range π ⊆ V)
    (hproper : ∀ x ∈ range π, ∀ U : Set P, IsOpen U → π ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U)
    (hX : ∀ x ∈ range π, IsAcyclicAt x) (hP : ∀ y : P, IsAcyclicAt y) (hs : Even s)
    (hτ : IsRelCocycleOn S V τ)
    (hpure : ∀ x ∈ range π, (GermTarget.ofSupport S hS).IsPureAt τ x) {j : ℕ}
    (hinj : ∀ b : singularCochain P ℂ j, singularCoboundary ℂ P ℂ j b = 0 →
      KillsRelCycles univ univ (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j)
        (singularCochainTransport ℂ π s τ) b) → KillsRelCycles univ univ b)
    {Y : singularCochain X ℂ (s + j)} (hY : IsRelCocycleOn S V Y)
    (hYP : ∀ z : singularChain P (s + j), singularChainBoundary P (s + j) z = 0 →
      Finsupp.linearCombination ℤ (singularCochainTransport ℂ π (s + j) Y) z = 0)
    {K : Set X} (hK : IsCompact K) (hKT : K ⊆ range π) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ V ∧ KillsRelCycles S N Y := by
  obtain ⟨a, hda, hval, hwit⟩ := exists_cochain_factor hV hS hTV hX hs hτ hpure hY
  have ha0 : KillsRelCycles univ univ a := by
    refine hinj a hda fun z _ hdz => ?_
    have hdz0 : singularChainBoundary P (s + j) z = 0 := eq_zero_of_mem_sdiff_univ hdz
    rw [← hval z hdz0]
    exact hYP z hdz0
  -- so the witnesses are null
  obtain ⟨N, c, hN, hKN, hNV, hc, hnull, hdiff⟩ := hwit K hK hKT
  have hc0 : KillsRelCycles univ (π ⁻¹' N) (singularCochainTransport ℂ π j c) := fun z hz hdz => by
    have h1 := hdiff z hz hdz
    rw [linearCombination_sub_cochain, ha0 z
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _)
      (singularChainsIn_mono (sdiff_subset_sdiff_left (subset_univ _)) _ hdz), zero_sub,
      neg_eq_zero] at h1
    exact h1
  obtain ⟨N', hN', hKN', hN'N, hk⟩ :=
    exists_nhd_killsCycles_of_pullback hπA hfib hproper hX hP hK hKT hN hKN hNV hc hc0
  refine ⟨N', hN', hKN', hN'N.trans hNV, killsRelCycles_of_sub
    (KillsRelCycles.mono hnull hN'N) ?_⟩
  let Φ : GermMap (GermTarget.ofSupport S hS) s V :=
    GermMap.cupPull (GermTarget.ofSupport S hS) hs τ hτ fun _ _ => rfl
  have h : KillsRelCycles S N' (Φ.toFun j c) := Φ.isNull_apply (hN'N.trans hNV) hk
  rwa [show Φ.toFun j c = cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ c from
    congrArg (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ) (singularCochainTransport_id j c)]
    at h

/-- **One stratum.**  A cocycle of `V` exact off the stratum and on its cover is exact, when the
product with the class of the stratum is injective on the cover. -/
theorem killsRelCycles_of_stratum (hπA : ∀ (a : A) y, π (a • y) = π y)
    (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y') (hV : IsOpen V) (hS : IsClosed S)
    (hST : range π = S ∩ V)
    (hproper : ∀ x ∈ range π, ∀ U : Set P, IsOpen U → π ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U)
    (hX : ∀ x ∈ range π, IsAcyclicAt x) (hP : ∀ y : P, IsAcyclicAt y) (hs : Even s)
    (hτ : IsRelCocycleOn S V τ)
    (hpure : ∀ x ∈ range π, (GermTarget.ofSupport S hS).IsPureAt τ x) {k : ℕ}
    (hinj : ∀ j, s + j = k → ∀ b : singularCochain P ℂ j, singularCoboundary ℂ P ℂ j b = 0 →
      KillsRelCycles univ univ (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j)
        (singularCochainTransport ℂ π s τ) b) → KillsRelCycles univ univ b)
    {y : singularCochain X ℂ k} (hy : IsRelCocycleOn univ V y)
    (hyP : KillsRelCycles univ univ (singularCochainTransport ℂ π k y))
    (hyT : KillsRelCycles univ (V \ S) y) : KillsRelCycles univ V y := by
  have hTV : range π ⊆ V := hST.le.trans inter_subset_right
  obtain ⟨Y, hY, hYy⟩ := exists_relCocycle_of_killsRelCycles hy hyT
  have hloc : ∀ K, IsCompact K → K ⊆ range π →
      ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ V ∧ KillsRelCycles S N Y := by
    intro K hK hKT
    rcases lt_or_ge k s with hks | hks
    · obtain ⟨N, hN, hKN, hNV, h⟩ := GermTarget.isNullAt_of_forall_singleton
        (D := GermTarget.ofSupport S hS)
        (fun x hx i hi => (hpure x hx).isNullAt (lt_of_le_of_lt hi hks)) K hK hKT V hV
        (hKT.trans hTV) Subset.rfl Y ⟨rfl, hY⟩
      exact ⟨N, hN, hKN, hNV, h⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hks
      refine exists_nhd_killsRelCycles hπA hfib hV hS hTV hproper hX hP hs hτ hpure (hinj j rfl)
        hY (fun z hz => ?_) hK hKT
      rw [← linearCombination_singularChainTransport (R := ℂ),
        hYy _ (singularChainBoundary_transport_eq_zero π hz),
        linearCombination_singularChainTransport (R := ℂ)]
      exact hyP z ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _)
        (boundary_mem_of_eq_zero hz _)
  intro z hz hdz
  have hdz0 : singularChainBoundary X k z = 0 :=
    eq_zero_of_mem_sdiff_univ hdz
  obtain ⟨L, hL, -, hzL, hmin⟩ := exists_compact_image (ContinuousMap.id X) z
  have hLV : L ⊆ V := hmin V hz
  obtain ⟨N, hN, hLN, hNV, hk⟩ := hloc (L ∩ S) (hL.inter_right hS)
    (hST ▸ fun x hx => ⟨hx.2, hLV hx.1⟩)
  have hk' : KillsRelCycles S (N ∪ V \ S) Y :=
    KillsRelCycles.union hS hN (hV.sdiff hS) (hY.mono (union_subset hNV sdiff_subset)) hk
      (killsRelCycles_of_isVanishingOn hY.1) fun i _ T hT =>
        killsRelCycles_of_isVanishingOn (hT.1.mono fun x hx => ⟨hx, hx.2.2⟩)
  rw [← hYy z hdz0]
  refine hk' z ((mem_singularChainsIn_iff z).2 fun σ hσ t => ?_)
    (boundary_mem_of_eq_zero hdz0 _)
  have hx := (mem_singularChainsIn_iff z).1 hzL σ hσ t
  by_cases hS' : SingularSimplex.toMap σ t ∈ S
  exacts [Or.inl (hLN ⟨hx, hS'⟩), Or.inr ⟨hLV hx, hS'⟩]

end StableMappingClass.Recon
