/-
Values of germs from test germs in every open part of every piece.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.BaseChange
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.TopDegree

/-!
# Values of germs from dense tests

Let pieces cover the fibre product off a closed set `S₁`, injectively off it.  A germ null near
the part of the fibre product in `S₁` may be taken to vanish there; its pull-back to a piece then
has compact support off the preimage of `S₁`, in finitely many path components of a neighbourhood.
When every open part of every piece has test germs, the value of the germ is the sum of its
integrals over the pieces, whatever the preimage of `S₁` is: subtracting tests makes the integral
over each component zero, and then the pull-back is exact away from the preimage.

## Main results

* `StableMappingClass.Recon.fibreValue_eq_sum_of_denseTests`: the value.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

section Germs

variable {W : Type u} [TopologicalSpace W] {k a n : ℕ}

/-- A cochain killing relative cycles kills those for a larger support. -/
theorem killsRelCycles_mono_left {S S' U : Set W} {w : singularCochain W ℂ k} (hSS : S ⊆ S')
    (h : KillsRelCycles S U w) : KillsRelCycles S' U w := fun z hz hdz =>
  h z hz (singularChainsIn_mono (sdiff_subset_sdiff_right hSS) _ hdz)

/-- The pull-back to a cycle of an exact cochain is zero. -/
theorem linearCombination_transport_coboundary {P : Type u} [TopologicalSpace P] (f : C(P, W))
    (β : singularCochain W ℂ k) {z : singularChain P (k + 1)}
    (hz : singularChainBoundary P (k + 1) z = 0) :
    Finsupp.linearCombination ℤ
      (singularCochainTransport ℂ f (k + 1) (singularCoboundary ℂ W ℂ k β)) z = 0 := by
  rw [singularCochainTransport_singularCoboundary, linearCombination_singularCoboundary_eq, hz,
    map_zero]

/-- A germ null near a set is, with the same extension and values, one vanishing near it. -/
theorem IsGermExtension.exists_vanishing {u : singularCochain W ℂ a} {S A : Set W} (hS : IsClosed S)
    (ha : Even a) (hu : IsRelCocycleOn S univ u) (hn : a + k = n) (hk : k ≠ 0)
    {c : singularCochain W ℂ k} {v : singularCochain W ℂ n} (hv : IsGermExtension u S c v)
    {N₁ : Set W} (hN₁ : IsOpen N₁) (hA : A ⊆ N₁) (hnull : KillsRelCycles univ N₁ c) :
    ∃ c', IsGermExtension u S c' v ∧ (∃ M, IsOpen M ∧ A ⊆ M ∧ IsVanishingOn c' M) ∧
      ∀ (P : Type u) [TopologicalSpace P] (f : C(P, W)) (z : singularChain P k),
        singularChainBoundary P k z = 0 →
          Finsupp.linearCombination ℤ (singularCochainTransport ℂ f k c') z =
            Finsupp.linearCombination ℤ (singularCochainTransport ℂ f k c) z := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  subst hn
  obtain ⟨β, -, hβ⟩ := hnull.exists_primitive
  obtain ⟨N, hN, hSN, hc, hvS, hkill⟩ := hv
  have hδ : ∀ U : Set W, IsRelCocycleOn univ U (singularCoboundary ℂ W ℂ b β) := fun U =>
    isRelCocycleOn_univ_iff.2 (by rw [singularCoboundary_sq_apply]; exact isVanishingOn_zero _ _)
  have hexact : KillsRelCycles univ N (singularCoboundary ℂ W ℂ b β) :=
    killsRelCycles_of_primitive (isVanishingOn_sdiff_univ β N)
      (by rw [sub_self]; exact isVanishingOn_zero _ _)
  refine ⟨c - singularCoboundary ℂ W ℂ b β,
    ⟨N, hN, hSN, isRelCocycleOn_univ_iff.2 ?_, hvS, ?_⟩, ⟨N₁, hN₁, hA, hβ⟩, fun P _ f z hz => ?_⟩
  · rw [map_sub]
    exact hc.2.sub (hδ N).2
  · rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    intro z hz hdz
    rw [linearCombination_add_cochain, hkill z hz hdz,
      killsRelCycles_cup_right ha hS (hu.mono (subset_univ N)) hexact z hz hdz, add_zero]
  · rw [map_sub, linearCombination_sub_cochain, linearCombination_transport_coboundary f β hz,
      sub_zero]

variable {ι : Type*} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)]

/-- The inclusion of a summand. -/
abbrev sigmaIncl (Z : ι → Type u) [∀ i, TopologicalSpace (Z i)] (i : ι) : C(Z i, Σ i, Z i) :=
  ⟨Sigma.mk i, continuous_sigmaMk⟩

/-- A simplex of a sum is one of a summand. -/
theorem exists_simplex_sigma (σ : (TopCat.toSSet.obj (TopCat.of (Σ i, Z i))) _⦋k⦌) :
    ∃ (i : ι) (τ : (TopCat.toSSet.obj (TopCat.of (Z i))) _⦋k⦌),
      σ = SingularSimplex.ofMap ((sigmaIncl Z i).comp (SingularSimplex.toMap τ)) := by
  obtain ⟨i, g, hg, he⟩ := (SingularSimplex.toMap σ).continuous.exists_lift_sigma
  refine ⟨i, SingularSimplex.ofMap ⟨g, hg⟩, SingularSimplex.ext_toMap fun t => ?_⟩
  rw [SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply, SingularSimplex.toMap_ofMap]
  exact congrFun he t

/-- Cochains on the summands are one on the sum. -/
theorem exists_cochain_sigma (γ : ∀ i, singularCochain (Z i) ℂ k) :
    ∃ γ' : singularCochain (Σ i, Z i) ℂ k, ∀ i σ,
      γ' (SingularSimplex.ofMap ((sigmaIncl Z i).comp (SingularSimplex.toMap σ))) = γ i σ := by
  classical
  choose i τ hτ using fun σ => exists_simplex_sigma (Z := Z) (k := k) σ
  refine ⟨fun σ => γ (i σ) (τ σ), fun j ρ => ?_⟩
  set σ := SingularSimplex.ofMap ((sigmaIncl Z j).comp (SingularSimplex.toMap ρ)) with hσ
  have he : ∀ t, Sigma.mk j (SingularSimplex.toMap ρ t) =
      (⟨i σ, SingularSimplex.toMap (τ σ) t⟩ : Σ i, Z i) := fun t => by
    have h := congrArg (fun s => SingularSimplex.toMap s t) (hτ σ)
    simp only [SingularSimplex.toMap_ofMap, ContinuousMap.comp_apply] at h
    rw [hσ] at h
    simpa [SingularSimplex.toMap_ofMap] using h
  have key : ∀ (j' : ι) (ρ' : (TopCat.toSSet.obj (TopCat.of (Z j'))) _⦋k⦌),
      (∀ t, Sigma.mk j (SingularSimplex.toMap ρ t) =
        (⟨j', SingularSimplex.toMap ρ' t⟩ : Σ i, Z i)) → γ j' ρ' = γ j ρ := fun j' ρ' h' => by
    obtain rfl : j = j' := congrArg Sigma.fst (h' (stdSimplex.vertex 0))
    exact congrArg _ (SingularSimplex.ext_toMap fun t => (sigma_mk_injective (h' t)).symm)
  exact key _ _ he

variable [T2Space W] [∀ i, CompactSpace (Z i)] [Finite ι]

/-- **Descent from the pieces.**  A germ which vanishes near `S ∩ S₁` and is on each piece exact
away from the preimage of `S₁` is exact near `S`. -/
theorem exists_killsRelCycles_of_pieces {S S₁ : Set W} (hS : IsCompact S) (hS₁ : IsClosed S₁)
    (r : ∀ i, C(Z i, W)) (hr : ∀ i z, r i z ∈ S) (hcov : S \ S₁ ⊆ ⋃ i, range (r i))
    (hinj : ∀ i j z z', r i z ∉ S₁ → r j z' = r i z → (⟨j, z'⟩ : Σ i, Z i) = ⟨i, z⟩)
    (hW : ∀ x ∈ S, IsAcyclicAt x) (hZ : ∀ p : Σ i, Z i, IsAcyclicAt p) (hk : k ≠ 0)
    {c : singularCochain W ℂ k} {N : Set W} (hN : IsOpen N) (hSN : S ⊆ N)
    (hc : IsRelCocycleOn univ N c) {M : Set W} (hM : IsOpen M) (hAM : S ∩ S₁ ⊆ M)
    (hcM : IsVanishingOn c M) {C : ∀ i, Set (Z i)} (hC : ∀ i, IsClosed (C i))
    (hCS₁ : ∀ i, Disjoint (C i) (r i ⁻¹' S₁))
    (hkill : ∀ i, KillsRelCycles (C i) univ (singularCochainTransport ℂ (r i) k c)) :
    ∃ N', IsOpen N' ∧ S ⊆ N' ∧ KillsRelCycles univ N' c := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  let f : C(Σ i, Z i, W) := ⟨fun p => r p.1 p.2, continuous_sigma fun i => (r i).continuous⟩
  choose γ hγC hγ using fun i => (hkill i).exists_primitive
  obtain ⟨γ₀, hγ₀⟩ := exists_cochain_sigma γ
  let U : Set (Σ i, Z i) := {p | p.2 ∉ C p.1}
  have hU : IsOpen U := isOpen_sigma_iff.2 fun i => (hC i).isOpen_compl
  obtain ⟨M', hM', hAM', hsub⟩ := GermTarget.exists_nhd_preimage_subset f hU
    (K := S ∩ S₁) fun p hp hpC => disjoint_left.1 (hCS₁ p.1) hpC hp.2
  refine exists_killsRelCycles_of_primitive_germ f hS hS₁ (fun x hx => ?_)
    (fun p q hp hq => hinj p.1 q.1 p.2 q.2 hp.2 hq) hW hZ hN hSN (fun p => hSN (hr p.1 p.2)) hc
    (hM.inter hM') (subset_inter hAM hAM') (β₁ := 0)
    (by rw [map_zero, sub_zero]; exact hcM.mono inter_subset_left) (γ₀ := γ₀) ?_ ?_
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hcov hx)
    exact ⟨⟨i, z⟩, hz⟩
  · intro σ _
    obtain ⟨i, τ, rfl⟩ := exists_simplex_sigma σ
    have e : singularCochainTransport ℂ (sigmaIncl Z i) b γ₀ = γ i := funext fun τ => hγ₀ i τ
    have hfi : f.comp (sigmaIncl Z i) = r i := ContinuousMap.ext fun _ => rfl
    change singularCochainTransport ℂ (sigmaIncl Z i) (b + 1)
      (singularCochainTransport ℂ f (b + 1) c - singularCoboundary ℂ (Σ i, Z i) ℂ b γ₀) τ = 0
    rw [map_sub, singularCochainTransport_singularCoboundary, e, singularCochainTransport_comp,
      hfi]
    exact hγ i τ fun _ => mem_univ _
  · refine killsRelCycles_of_isVanishingOn fun σ hσ => ?_
    obtain ⟨i, τ, rfl⟩ := exists_simplex_sigma σ
    rw [map_zero, zero_sub, Pi.neg_apply, hγ₀, hγC i τ fun t => ⟨mem_univ _, ?_⟩, neg_zero]
    have ht := hsub (hσ t).2
    rw [SingularSimplex.toMap_ofMap] at ht
    exact ht

end Germs

/-- The part in one of finitely many disjoint open sets covering a closed set is closed. -/
theorem isClosed_inter_of_pairwiseDisjoint {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    (hK : IsClosed K) {t : Finset (Set Z)} (ht : ∀ O ∈ t, IsOpen O)
    (hdisj : (t : Set (Set Z)).PairwiseDisjoint id) (hcov : K ⊆ ⋃ O ∈ t, O) {O : Set Z}
    (hO : O ∈ t) : IsClosed (K ∩ O) := by
  classical
  rw [show K ∩ O = K \ ⋃ O' ∈ t.erase O, O' from Subset.antisymm (fun x hx => ⟨hx.1,
      fun hx' => by
        obtain ⟨O', hO', hxO'⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hdisj hO (Finset.mem_of_mem_erase hO')
          (Finset.ne_of_mem_erase hO').symm) hx.2 hxO'⟩) fun x hx => ?_]
  · exact hK.inter (isClosed_compl_iff.2
      (isOpen_biUnion fun O' hO' => ht O' (Finset.mem_of_mem_erase hO')))
  obtain ⟨O', hO', hxO'⟩ := mem_iUnion₂.1 (hcov hx.1)
  rcases eq_or_ne O' O with rfl | hne
  · exact ⟨hx.1, hxO'⟩
  · exact absurd (mem_iUnion₂.2 ⟨O', Finset.mem_erase.2 ⟨hne, hO'⟩, hxO'⟩) hx.2

/-- A preconnected set in a union of finitely many disjoint open sets lies in one it meets. -/
theorem subset_of_isPreconnected_of_pairwiseDisjoint {Z : Type*} [TopologicalSpace Z]
    {A : Set Z} (hA : IsPreconnected A) {t : Finset (Set Z)} (ht : ∀ O ∈ t, IsOpen O)
    (hdisj : (t : Set (Set Z)).PairwiseDisjoint id) (hcov : A ⊆ ⋃ O ∈ t, O) {O : Set Z}
    (hO : O ∈ t) (hmeet : (A ∩ O).Nonempty) : A ⊆ O := by
  classical
  refine hA.subset_left_of_subset_union (v := ⋃ O' ∈ t.erase O, O') (ht O hO)
    (isOpen_biUnion fun O' hO' => ht O' (Finset.mem_of_mem_erase hO')) ?_ ?_ hmeet
  · refine disjoint_iUnion₂_right.2 fun O' hO' => ?_
    exact hdisj hO (Finset.mem_of_mem_erase hO') (Finset.ne_of_mem_erase hO').symm
  · intro x hx
    obtain ⟨O', hO', hs⟩ := mem_iUnion₂.1 (hcov hx)
    rcases eq_or_ne O' O with rfl | hne
    · exact Or.inl hs
    · exact Or.inr (mem_iUnion₂.2 ⟨O', Finset.mem_erase.2 ⟨hne, hO'⟩, hs⟩)

section Components

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {d : ℕ} {weight : Z → ℕ}
  {chart : Z → OrbifoldChart d Z}

/-- **Components of a neighbourhood**: a compact set in an open one lies in finitely many disjoint
path connected open sets with closures in it. -/
theorem exists_components (h : IsOrbifoldAtlas weight chart) {K U : Set Z} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ t : Finset (Set Z), (∀ O ∈ t, IsOpen O ∧ closure O ⊆ U ∧
      ∃ x ∈ O, ∀ y ∈ O, JoinedIn O x y) ∧ (t : Set (Set Z)).PairwiseDisjoint id ∧
      K ⊆ ⋃ O ∈ t, O := by
  classical
  obtain ⟨V, hV, hKV, hVU⟩ :=
    normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => pathComponentIn V x.1)
    (fun x => isOpen_pathComponentIn h hV x.1)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_pathComponentIn_self (hKV hx)⟩
  refine ⟨s.image fun x => pathComponentIn V x.1, fun O hO => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hO
    exact ⟨isOpen_pathComponentIn h hV x.1, (closure_mono pathComponentIn_subset).trans hVU,
      x.1, mem_pathComponentIn_self (hKV x.2),
      (isPathConnected_pathComponentIn (hKV x.2)).joinedIn _ (mem_pathComponentIn_self (hKV x.2))⟩
  · intro O hO O' hO' hne
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hO'
    exact disjoint_left.2 fun z (hx : z ∈ pathComponentIn V x.1) hy => hne
      ((pathComponentIn_congr hx).symm.trans (pathComponentIn_congr hy))
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hy, hxy⟩

/-- **Subtracting one test for each component** leaves a cochain which is exact off their
closures, with value zero. -/
theorem exists_killsRelCycles_sub_sum (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {K : Set Z} (hK : IsClosed K) {a : singularCochain Z ℂ (2 * d)} (ha : IsRelCocycleOn K univ a)
    {t : Finset (Set Z)} (ht : ∀ O ∈ t, IsOpen O ∧ ∃ x ∈ O, ∀ y ∈ O, JoinedIn O x y)
    (hdisj : (t : Set (Set Z)).PairwiseDisjoint id) (hcov : K ⊆ ⋃ O ∈ t, O)
    {b : t → singularCochain Z ℂ (2 * d)}
    (hb : ∀ O : t, ∃ K', IsClosed K' ∧ K' ⊆ O.1 ∧ IsRelCocycleOn K' univ (b O))
    (hb0 : ∀ O : t, Finsupp.linearCombination ℤ (b O) h.fundamentalCycle.1 ≠ 0) :
    ∃ μ : t → ℂ, KillsRelCycles (⋃ O : t, closure O.1) univ (a - ∑ O, μ O • b O) := by
  classical
  -- the parts of the cochain
  have hopen : ∀ O ∈ t, IsOpen O := fun O hO => (ht O hO).1
  have hclosed : ∀ O : t, IsClosed (K ∩ O.1) := fun O =>
    isClosed_inter_of_pairwiseDisjoint hK hopen hdisj hcov O.2
  have hpart : ∀ O : t, ∃ p : singularCochain Z ℂ (2 * d), IsRelCocycleOn (K ∩ O.1) univ p ∧
      IsVanishingOn (p - a) O.1 := fun O => by
    obtain ⟨p, hp, hpa, hp0⟩ := exists_glue_of_eq (hopen O.1 O.2) (hclosed O).isOpen_compl (c' := 0)
      (ha.2.mono (subset_univ _)) (by rw [map_zero]; exact isVanishingOn_zero _ _)
      (by rw [sub_zero]; exact ha.1.mono fun x hx => ⟨mem_univ x, fun hxK => hx.2 ⟨hxK, hx.1⟩⟩)
    refine ⟨p, ⟨(sub_zero p ▸ hp0).mono fun x hx => hx.2, hp.mono fun x _ => ?_⟩, hpa⟩
    exact (em (x ∈ O.1)).imp id fun hx hxK => hx hxK.2
  choose p hp hpa using hpart
  choose K' hK' hK'O hbK using hb
  set z := h.fundamentalCycle.1
  let μ : t → ℂ := fun O =>
    Finsupp.linearCombination ℤ (p O) z / Finsupp.linearCombination ℤ (b O) z
  have hother : ∀ O O' : t, O' ≠ O → IsVanishingOn (p O') O.1 := fun O O' hne =>
    (hp O').1.mono fun x hx => ⟨mem_univ x, fun hx' => disjoint_left.1
      (hdisj O'.2 O.2 fun e => hne (Subtype.ext e)) hx'.2 hx⟩
  -- away from the parts
  have hrest : KillsRelCycles K univ (a - ∑ O, p O) := by
    refine killsRelCycles_univ_of_nhd hK ⟨?_, ?_⟩ (isOpen_biUnion fun O hO => (ht O hO).1) hcov
      (killsRelCycles_of_isVanishingOn fun σ hσ => ?_)
    · refine ha.1.sub fun σ hσ => ?_
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun O _ =>
        (hp O).1 σ fun s => ⟨mem_univ _, fun hs => (hσ s).2 hs.1⟩
    · rw [map_sub, map_sum]
      refine ha.2.sub fun σ hσ => ?_
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun O _ => (hp O).2 σ hσ
    · obtain ⟨O, hO, hx⟩ := mem_iUnion₂.1 (hσ (stdSimplex.vertex 0))
      have hrange : range (SingularSimplex.toMap σ) ⊆ O :=
        subset_of_isPreconnected_of_pairwiseDisjoint
          (isPreconnected_range (SingularSimplex.toMap σ).continuous) hopen hdisj
          (range_subset_iff.2 hσ) hO ⟨_, mem_range_self (stdSimplex.vertex 0), hx⟩
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (⟨O, hO⟩ : t)
        (fun O' _ hne => hother ⟨O, hO⟩ O' hne σ fun s => hrange (mem_range_self s))
        (fun hn => absurd (Finset.mem_univ _) hn)]
      have := hpa ⟨O, hO⟩ σ fun s => hrange (mem_range_self s)
      rw [Pi.sub_apply, sub_eq_zero] at this
      rw [this, sub_self]
  -- on each part
  have hone : ∀ O : t, KillsRelCycles (closure O.1) univ (p O - μ O • b O) := fun O => by
    obtain ⟨hO, x, -, hj⟩ := ht O.1 O.2
    have hclosed : IsClosed (K ∩ O.1 ∪ K' O) := (hclosed O).union (hK' O)
    refine killsRelCycles_mono_left subset_closure (killsRelCycles_of_joinedIn h hd hO hj
      hclosed.isCompact (union_subset inter_subset_right (hK'O O)) ⟨?_, ?_⟩ ?_)
    · exact ((hp O).1.mono fun y hy => ⟨hy.1, fun hy' => hy.2 (Or.inl hy')⟩).sub
        (((hbK O).1.mono fun y hy => ⟨hy.1, fun hy' => hy.2 (Or.inr hy')⟩).smul _)
    · rw [map_sub, map_smul]
      exact (hp O).2.sub ((hbK O).2.smul _)
    · rw [linearCombination_sub_cochain, linearCombination_smul_cochain, smul_eq_mul,
        div_mul_cancel₀ _ (hb0 O), sub_self]
  refine ⟨μ, fun w hw hdw => ?_⟩
  have e : a - ∑ O, μ O • b O = (a - ∑ O, p O) + ∑ O, (p O - μ O • b O) := by
    rw [Finset.sum_sub_distrib]
    abel
  rw [e, linearCombination_add_cochain, hrest w hw
    (singularChainsIn_mono (sdiff_subset_sdiff_right fun x hx => ?_) _ hdw), zero_add]
  · induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => simp
    | @insert O s hO ih =>
      rw [Finset.sum_insert hO, linearCombination_add_cochain, ih, add_zero,
        killsRelCycles_mono_left (subset_iUnion (fun O : t => closure O.1) O) (hone O) w hw hdw]
  · obtain ⟨O, hO, hxO⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨O, hO⟩, subset_closure hxO⟩

end Components

variable {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P]
  {dX dY dP : ℕ} {wX : X → ℕ} {cX : X → OrbifoldChart dX X} {wY : Y → ℕ}
  {cY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {cP : P → OrbifoldChart dP P}
  {ι : Type} [Finite ι] {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  [∀ i, CompactSpace (Z i)] {m : ℕ} {wZ : ∀ i, Z i → ℕ} {cZ : ∀ i, Z i → OrbifoldChart m (Z i)}
  (hX : IsOrbifoldAtlas wX cX) (hY : IsOrbifoldAtlas wY cY) (hP : IsOrbifoldAtlas wP cP)
  (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i)) {ξ : C(X, Y)} {p : C(P, Y)}

/-- The value is linear. -/
theorem fibreValue_sub_sum {J : Type*} (s : Finset J) (μ : J → ℂ)
    (v : singularCochain (P × X) ℂ (2 * dP + 2 * dX))
    (v' : J → singularCochain (P × X) ℂ (2 * dP + 2 * dX)) :
    fibreValue hP hX (v - ∑ o ∈ s, μ o • v' o) =
      fibreValue hP hX v - ∑ o ∈ s, μ o * fibreValue hP hX (v' o) := by
  let L : singularCochain (P × X) ℂ (2 * dP + 2 * dX) →ₗ[ℂ] ℂ :=
    ((hP.fundamentalCycle.2 : ℂ)⁻¹ * (hX.fundamentalCycle.2 : ℂ)⁻¹) • evalChainCochain
      (crossChain (2 * dP + 2 * dX) hP.fundamentalCycle.1 hX.fundamentalCycle.1)
  have hL : ∀ x, L x = fibreValue hP hX x := fun x => rfl
  simp only [← hL, map_sub, map_sum, map_smul, smul_eq_mul]

/-- **A test for an open part**: when each open part of each piece has test germs, an open part
off `S₁` has one vanishing near `S₁` and near the rest of the pieces. -/
theorem exists_test_off (hm : m ≠ 0) (hdim : 2 * dY + 2 * m = 2 * dP + 2 * dX)
    {T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY)} (hT : IsGraphCocycle hX hY ξ T)
    (r : ∀ i, C(Z i, P × X)) (hr : ∀ i z, r i z ∈ fibreSet ξ p) {S₁ : Set (P × X)}
    (hS₁ : IsClosed S₁)
    (hinj : ∀ i j z z', r i z ∉ S₁ → r j z' = r i z → (⟨j, z'⟩ : Σ i, Z i) = ⟨i, z⟩)
    (htest : ∀ i (O : Set (Z i)), IsOpen O → O.Nonempty → ∃ z ∈ O, ∀ S', IsClosed S' →
      r i z ∉ S' → HasUnitTest hX hY hP hZ ξ p r S' i)
    {i : ι} {O : Set (Z i)} (hO : IsOpen O) (hne' : O.Nonempty) (hOS₁ : O ⊆ (r i ⁻¹' S₁)ᶜ) :
    ∃ (c' : singularCochain (P × X) ℂ (2 * m))
      (v' : singularCochain (P × X) ℂ (2 * dP + 2 * dX)) (M' : Set (P × X)),
      IsOpen M' ∧ fibreSet ξ p ∩ S₁ ⊆ M' ∧ IsVanishingOn c' M' ∧
      IsGermExtension (graphPull p T) (fibreSet ξ p) c' v' ∧
      (∀ j z, (∀ h : j = i, h ▸ z ∉ O) → r j z ∈ M') ∧
      fibreValue hP hX v' = pieceValue hZ r i c' ∧ pieceValue hZ r i c' ≠ 0 := by
  have hSc : IsClosed (fibreSet ξ p) :=
    isClosed_eq (p.continuous.comp continuous_fst) (ξ.continuous.comp continuous_snd)
  have hu := isRelCocycleOn_graphPull hX hY hT (p := p)
  have hk : 2 * m ≠ 0 := by omega
  have hz : singularChainBoundary (Z i) (2 * m) (hZ i).fundamentalCycle.1 = 0 :=
    (hZ i).isIntegrationCycle.boundary_eq_zero
  obtain ⟨z, hzO, hztest⟩ := htest i O hO hne'
  let f : C(Σ i, Z i, P × X) := ⟨fun q => r q.1 q.2, continuous_sigma fun i => (r i).continuous⟩
  set S' := S₁ ∪ f '' (Sigma.mk i '' O)ᶜ with hS'
  have hS'c : IsClosed S' := hS₁.union
    ((isOpenMap_sigmaMk _ hO).isClosed_compl.isCompact.image f.continuous).isClosed
  have hzS₁ : r i z ∉ S₁ := hOS₁ hzO
  have hzS' : r i z ∉ S' := by
    rintro (h | ⟨⟨j, z'⟩, hj, he⟩)
    · exact hzS₁ h
    · exact hj ⟨z, hzO, (hinj i j z z' hzS₁ he).symm⟩
  obtain ⟨c₁, v₁, hv₁, ⟨N', hN', hSN', hk'⟩, -, heq, hne⟩ := hztest S' hS'c hzS' T hT
  obtain ⟨c', hv', ⟨M', hM', hSM', hc'M'⟩, hval'⟩ :=
    hv₁.exists_vanishing hSc (even_two_mul dY) hu hdim hk hN' hSN' hk'
  have hp' : pieceValue hZ r i c' = pieceValue hZ r i c₁ := by
    rw [pieceValue, pieceValue, hval' (Z i) (r i) _ hz]
  refine ⟨c', v₁, M', hM', fun w hw => hSM' ⟨hw.1, Or.inl hw.2⟩, hc'M', hv', fun j w hw => ?_,
    heq.trans hp'.symm, hp'.symm ▸ hne⟩
  refine hSM' ⟨hr j w, Or.inr ⟨⟨j, w⟩, ?_, rfl⟩⟩
  rintro ⟨w', hw', he⟩
  obtain rfl : i = j := congrArg Sigma.fst he
  exact hw rfl (sigma_mk_injective he ▸ hw')

/-- **The value from dense tests.**  For pieces covering the fibre product injectively off `S₁`,
each of whose open parts has test germs, the value of a germ null near `S₁` is the sum of its
integrals over the pieces. -/
theorem fibreValue_eq_sum_of_denseTests (hm : m ≠ 0)
    (hdim : 2 * dY + 2 * m = 2 * dP + 2 * dX)
    {T : singularCocyclesB ℂ (Y × X) ℂ (2 * dY)} (hT : IsGraphCocycle hX hY ξ T)
    (r : ∀ i, C(Z i, P × X)) (hr : ∀ i z, r i z ∈ fibreSet ξ p) {S₁ : Set (P × X)}
    (hS₁ : IsClosed S₁) (hcov : fibreSet ξ p \ S₁ ⊆ ⋃ i, range (r i))
    (hinj : ∀ i j z z', r i z ∉ S₁ → r j z' = r i z → (⟨j, z'⟩ : Σ i, Z i) = ⟨i, z⟩)
    (htest : ∀ i (O : Set (Z i)), IsOpen O → O.Nonempty → ∃ z ∈ O, ∀ S', IsClosed S' →
      r i z ∉ S' → HasUnitTest hX hY hP hZ ξ p r S' i)
    {c : singularCochain (P × X) ℂ (2 * m)} {v : singularCochain (P × X) ℂ (2 * dP + 2 * dX)}
    (hv : IsGermExtension (graphPull p T) (fibreSet ξ p) c v)
    (hnull : ∃ N₁, IsOpen N₁ ∧ fibreSet ξ p ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ c) :
    fibreValue hP hX v = ∑ᶠ i, pieceValue hZ r i c := by
  classical
  have := Fintype.ofFinite ι
  have hSc : IsClosed (fibreSet ξ p) :=
    isClosed_eq (p.continuous.comp continuous_fst) (ξ.continuous.comp continuous_snd)
  have hu := isRelCocycleOn_graphPull hX hY hT (p := p)
  have hk : 2 * m ≠ 0 := by omega
  have hz : ∀ i, singularChainBoundary (Z i) (2 * m) (hZ i).fundamentalCycle.1 = 0 := fun i =>
    (hZ i).isIntegrationCycle.boundary_eq_zero
  obtain ⟨N₁, hN₁, hSN₁, hk₁⟩ := hnull
  obtain ⟨c₀, hv₀, ⟨M, hM, hSM, hc₀M⟩, hval⟩ :=
    hv.exists_vanishing hSc (even_two_mul dY) hu hdim hk hN₁ hSN₁ hk₁
  have hpv : ∀ i, pieceValue hZ r i c = pieceValue hZ r i c₀ := fun i =>
    by rw [pieceValue, pieceValue, hval (Z i) (r i) _ (hz i)]
  simp only [hpv]
  -- the supports and their components
  have hK : ∀ i, r i ⁻¹' Mᶜ ⊆ (r i ⁻¹' S₁)ᶜ := fun i z hz hzS => hz (hSM ⟨hr i z, hzS⟩)
  choose t htO htd htc using fun i => exists_components (hZ i)
    ((hM.isClosed_compl.preimage (r i).continuous).isCompact)
    (hS₁.preimage (r i).continuous).isOpen_compl (hK i)
  let J : Type u := Σ i, ↥(t i)
  have hJ := fun o : J => exists_test_off hX hY hP hZ hm hdim hT r hr hS₁ hinj htest
    (htO o.1 o.2.1 o.2.2).1
    (let ⟨x, hx, _⟩ := (htO o.1 o.2.1 o.2.2).2.2; ⟨x, hx⟩)
    (subset_closure.trans (htO o.1 o.2.1 o.2.2).2.1)
  choose c' v' M' hM' hSM' hc'M' hv' hoff heq hne using hJ
  have hpiece : ∀ i, ∀ O : t i, ∃ K', IsClosed K' ∧ K' ⊆ O.1 ∧
      IsRelCocycleOn K' univ (singularCochainTransport ℂ (r i) (2 * m) (c' ⟨i, O⟩)) := fun i O => by
    refine ⟨r i ⁻¹' (M' ⟨i, O⟩)ᶜ, (hM' _).isClosed_compl.preimage (r i).continuous,
      fun z hz => by_contra fun hzO => hz (hoff ⟨i, O⟩ i z fun _ => hzO), ?_, ?_⟩
    · exact (isVanishingOn_transport _ (hc'M' _)).mono fun z hz => not_not.1 hz.2
    · obtain ⟨N, -, hSN, hcN, -, -⟩ := hv' ⟨i, O⟩
      rw [← singularCochainTransport_singularCoboundary]
      exact (isVanishingOn_transport (r i) hcN.2).mono fun z _ => hSN (hr i z)
  have hsum : ∀ i, ∃ μ : t i → ℂ, KillsRelCycles (⋃ O : t i, closure O.1) univ
      (singularCochainTransport ℂ (r i) (2 * m) c₀ -
        ∑ O, μ O • singularCochainTransport ℂ (r i) (2 * m) (c' ⟨i, O⟩)) := fun i => by
    refine exists_killsRelCycles_sub_sum (hZ i) hm (hM.isClosed_compl.preimage (r i).continuous)
      ⟨(isVanishingOn_transport _ hc₀M).mono fun z hz => not_not.1 hz.2, ?_⟩
      (fun O hO => ⟨(htO i O hO).1, (htO i O hO).2.2⟩) (htd i) (htc i) (hpiece i) fun O h0 =>
      hne ⟨i, O⟩ (by rw [pieceValue, h0, mul_zero])
    obtain ⟨N, -, hSN, hcN, -, -⟩ := hv₀
    rw [← singularCochainTransport_singularCoboundary]
    exact (isVanishingOn_transport (r i) hcN.2).mono fun z _ => hSN (hr i z)
  choose μ hμ using hsum
  -- the corrected germ
  let cd := c₀ - ∑ o : J, μ o.1 o.2 • c' o
  let vd := v - ∑ o : J, μ o.1 o.2 • v' o
  have hext : IsGermExtension (graphPull p T) (fibreSet ξ p) cd vd := by
    have key : ∀ s : Finset J, IsGermExtension (graphPull p T) (fibreSet ξ p)
        (∑ o ∈ s, μ o.1 o.2 • c' o) (∑ o ∈ s, μ o.1 o.2 • v' o) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact isGermExtension_zero _
      | @insert o s ho ih =>
        rw [Finset.sum_insert ho, Finset.sum_insert ho]
        exact ((hv' o).smul _).add ih
    have := hv₀.add ((key Finset.univ).smul (-1))
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have htr : ∀ i, singularCochainTransport ℂ (r i) (2 * m) cd =
      singularCochainTransport ℂ (r i) (2 * m) c₀ -
        ∑ O : t i, μ i O • singularCochainTransport ℂ (r i) (2 * m) (c' ⟨i, O⟩) := fun i => by
    simp only [cd, map_sub, map_sum, map_smul]
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ i) h]
    refine Finset.sum_eq_zero fun O _ => ?_
    rw [isVanishingOn_univ_iff.1 ((isVanishingOn_transport _ (hc'M' ⟨j, O⟩)).mono
      fun z _ => hoff ⟨j, O⟩ i z fun h => absurd h.symm hj), smul_zero]
  obtain ⟨N, hN, hSN, hcN, -, -⟩ := id hext
  obtain ⟨N', hN', hSN', hk'⟩ := exists_killsRelCycles_of_pieces hSc.isCompact hS₁ r hr hcov hinj
    (fun x _ => isAcyclicAt_of_isOrbifoldAtlas (hP.prod hX) x) (isAcyclicAt_sigma hZ) hk hN hSN hcN
    (hM.inter (isOpen_iInter_of_finite hM'))
    (subset_inter hSM (subset_iInter hSM'))
    (by
      refine (hc₀M.mono inter_subset_left).sub fun σ hσ => ?_
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun o _ => by
        rw [Pi.smul_apply, hc'M' o σ fun s => mem_iInter.1 (hσ s).2 o, smul_zero])
    (C := fun i => ⋃ O : t i, closure O.1)
    (fun i => isClosed_iUnion_of_finite fun _ => isClosed_closure)
    (fun i => disjoint_left.2 fun z hz hzS => by
      obtain ⟨O, hO⟩ := mem_iUnion.1 hz
      exact (htO i O.1 O.2).2.1 hO hzS)
    (fun i => (htr i).symm ▸ hμ i)
  -- its value is zero, as are those on the pieces
  have h0 : fibreValue hP hX vd = 0 := by
    rw [fibreValue, value_eq_zero_of_null hSc hdim (even_two_mul dY) hu hext hN' hSN' hk'
      (singularChainBoundary_crossChain rfl hP.isIntegrationCycle.boundary_eq_zero
        hX.isIntegrationCycle.boundary_eq_zero), mul_zero]
  have hi : ∀ i, pieceValue hZ r i c₀ = ∑ O : t i, μ i O * pieceValue hZ r i (c' ⟨i, O⟩) :=
    fun i => by
    have h := hμ i _ ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
      (show singularChainBoundary (Z i) (2 * m) (hZ i).fundamentalCycle.1 ∈ _ by
        rw [hz i]; exact Submodule.zero_mem _)
    rw [linearCombination_sub_cochain, sub_eq_zero] at h
    simp only [pieceValue, h, mul_left_comm (μ i _), ← Finset.mul_sum]
    congr 1
    exact (map_sum (evalChainCochain (hZ i).fundamentalCycle.1) _ _).trans
      (Finset.sum_congr rfl fun O _ => ((evalChainCochain _).map_smul _ _).trans (smul_eq_mul _ _))
  have hvd : fibreValue hP hX vd =
      fibreValue hP hX v - ∑ o : J, μ o.1 o.2 * fibreValue hP hX (v' o) :=
    fibreValue_sub_sum hX hP _ _ _ _
  rw [finsum_eq_sum_of_fintype, sub_eq_zero.1 (hvd.symm.trans h0), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hi i]
  exact Finset.sum_congr rfl fun O _ => congrArg _ (heq ⟨i, O⟩)

end StableMappingClass.Recon
