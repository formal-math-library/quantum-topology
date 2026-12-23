/-
The value of a supported product with a germ along a cover of the support.
-/
import Canon.Lemmas.Manifold.SphereProduct
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Cover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermCover

/-!
# Values of germs along a cover

Let `u` be a cocycle of even degree supported on a compact set `S` and `z` a cycle.  A cocycle `c`
defined near `S` has, for an extension `v` of `u ∪ c` vanishing off `S`, the value `v z`, which
depends on the germ of `c` alone.  When maps `r i : Z i → S` cover `S` injectively off a small set
and `c` is null near that set, the value is a combination of the values of the pull-backs on
cycles detecting the top degree of the pieces; the scalars are fixed by test germs, each seen by
one piece only.  A piece where the value of a test germ is that of its pull-back has scalar one.

## Main definitions

* `StableMappingClass.Recon.IsGermExtension`: `v` extends `u ∪ c`.

## Main results

* `exists_coeff_of_cover`, `exists_coeff_of_points`: the combination.
* `value_eq_sum_of_tests`: unit scalars from test germs.
* `isGermExtension_of_cocycle`: a cocycle defined everywhere extends itself.
-/

open AlgebraicTopology Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- **Unit scalars**: each piece has a test whose value is its value on that piece alone. -/
theorem value_eq_sum_of_tests {ι α : Type*} {P : α → Prop} {K : α → ℂ} {L : ι → α → ℂ}
    {lam : ι → ℂ} (h : ∀ c, P c → K c = ∑ᶠ i, lam i * L i c)
    (htest : ∀ i, ∃ c, P c ∧ (∀ j, j ≠ i → L j c = 0) ∧ K c = L i c ∧ L i c ≠ 0) {c : α}
    (hc : P c) : K c = ∑ᶠ i, L i c := by
  have hone : ∀ i, lam i = 1 := fun i => by
    obtain ⟨c, hc, hoff, heq, hne⟩ := htest i
    have h1 := h c hc
    rw [finsum_eq_single _ i fun j hj => by rw [hoff j hj, mul_zero], heq] at h1
    exact mul_right_cancel₀ hne (h1.symm.trans (one_mul _).symm)
  simpa [hone] using h c hc

variable {W : Type u} [TopologicalSpace W] {S S₁ : Set W} {a b n : ℕ}

/-- A sum of null cochains is null. -/
private theorem killsRelCycles_add {N : Set W} {T T' : singularCochain W ℂ n}
    (h : KillsRelCycles S N T) (h' : KillsRelCycles S N T') : KillsRelCycles S N (T + T') :=
  fun z hz hdz => by rw [linearCombination_add_cochain, h z hz hdz, h' z hz hdz, add_zero]

/-- A multiple of a null cochain is null. -/
private theorem killsRelCycles_smul {N : Set W} {T : singularCochain W ℂ n} (t : ℂ)
    (h : KillsRelCycles S N T) : KillsRelCycles S N (t • T) := fun z hz hdz =>
  ((evalChainCochain z).map_smul t T).trans (by
    show t • Finsupp.linearCombination ℤ T z = 0
    rw [h z hz hdz, smul_zero])

/-- Chains are chains of the whole space. -/
private theorem mem_chainsIn_univ {k : ℕ} (c : singularChain W k) :
    c ∈ singularChainsIn W univ k :=
  (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _

/-- The pull-back of cochains is the induced map. -/
private theorem transport_eq_map {P : Type u} [TopologicalSpace P] (f : C(P, W)) (k : ℕ)
    (φ : singularCochain W ℂ k) :
    singularCochainTransport ℂ f k φ = singularCochainMap ℂ ℂ k f φ :=
  funext fun σ => congrArg φ (SingularSimplex.ext_toMap fun t => by
    rw [SingularSimplex.toMap_ofMap, toMap_toSSet_map]; rfl)

/-- The value of a pulled back cochain at a point. -/
private theorem transport_vertexAt {P : Type u} [TopologicalSpace P] (f : C(P, W))
    (φ : singularCochain W ℂ 0) (x : P) :
    singularCochainTransport ℂ f 0 φ (SingularSimplex.vertexAt x) =
      φ (SingularSimplex.vertexAt (f x)) :=
  congrArg φ (SingularSimplex.ext_toMap fun t => by
    rw [SingularSimplex.toMap_ofMap, toMap_vertexAt_apply]
    exact congrArg f (toMap_vertexAt_apply x t))

/-- A cochain whose pull-back along an embedding is null is null on the range. -/
private theorem killsRelCycles_range_of_transport {P : Type u} [TopologicalSpace P] {k : ℕ}
    (g : C(P, W)) (hg : IsEmbedding g) {w : singularCochain W ℂ k}
    (h : KillsRelCycles univ univ (singularCochainTransport ℂ g k w)) :
    KillsRelCycles univ (range g) w := by
  intro z hz hdz
  obtain ⟨v, hv, rfl⟩ := exists_singularChainPush_restrict_eq hz (eq_zero_of_mem_sdiff_univ hdz)
  let e := hg.toHomeomorph
  have he : (ContinuousMap.id W).restrict (range g) = g.comp (e.symm : C(range g, P)) := by
    ext y
    exact congrArg Subtype.val (e.apply_symm_apply y).symm
  rw [he, singularChainPush_comp, ← linearCombination_singularCochainMap_eq (R := ℂ),
    ← transport_eq_map]
  refine h _ ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) ?_
  rw [singularChainBoundary_singularChainPush, hv, map_zero]
  exact Submodule.zero_mem _

/-- The cochain `v` vanishing off `S` extends the product of `u` with the germ `c` near `S`. -/
def IsGermExtension (u : singularCochain W ℂ a) (S : Set W) (c : singularCochain W ℂ b)
    (v : singularCochain W ℂ n) : Prop :=
  ∃ N, IsOpen N ∧ S ⊆ N ∧ IsRelCocycleOn univ N c ∧ IsRelCocycleOn S univ v ∧
    KillsRelCycles S N (v - cochainCupAux (LinearMap.mul ℂ ℂ) a b n u c)

/-- A cocycle supported on `S` which is null near `S` is null. -/
theorem killsRelCycles_univ_of_nhd (hS : IsClosed S) {k : ℕ} {v : singularCochain W ℂ k}
    (hv : IsRelCocycleOn S univ v) {N : Set W} (hN : IsOpen N) (hSN : S ⊆ N)
    (hk : KillsRelCycles S N v) : KillsRelCycles S univ v := by
  have hu : N ∪ Sᶜ = univ := eq_univ_of_forall fun x => (em (x ∈ S)).imp (@hSN x) id
  rw [← hu]
  refine KillsRelCycles.union hS hN hS.isOpen_compl (hu.symm ▸ hv) hk
    (killsRelCycles_of_isVanishingOn (hv.1.mono fun x hx => ⟨mem_univ x, hx⟩))
    fun j _ T' hT' => killsRelCycles_of_isVanishingOn (hT'.1.mono fun x hx => ⟨hx, hx.2⟩)

/-- A cocycle defined everywhere extends itself. -/
theorem isGermExtension_of_cocycle (hn : a + b = n) (ha : Even a)
    {u : singularCochain W ℂ a} (hu : IsRelCocycleOn S univ u) {c : singularCochain W ℂ b}
    (hc : IsRelCocycleOn univ univ c) :
    IsGermExtension u S c (cochainCupAux (LinearMap.mul ℂ ℂ) a b n u c) := by
  subst hn
  refine ⟨univ, isOpen_univ, subset_univ _, hc,
    ⟨hu.1.cochainCupAux_left (LinearMap.mul ℂ ℂ) b (a + b) c, ?_⟩,
    killsRelCycles_of_isVanishingOn (by rw [sub_self]; exact isVanishingOn_zero _ _)⟩
  have h := isVanishingOn_coboundary_cup ha hu.2 c
  have hc' := hc.2.cochainCupAux_right (LinearMap.mul ℂ ℂ) a (a + (b + 1)) u
  intro σ hσ
  have h1 := h σ hσ
  have h2 := hc' σ hσ
  simp only [Pi.sub_apply] at h1
  linear_combination h2 - h1

/-- Extensions of two germs add up. -/
theorem IsGermExtension.add {u : singularCochain W ℂ a} {c c' : singularCochain W ℂ b}
    {v v' : singularCochain W ℂ n} (h : IsGermExtension u S c v) (h' : IsGermExtension u S c' v') :
    IsGermExtension u S (c + c') (v + v') := by
  obtain ⟨N, hN, hSN, hc, hv, hk⟩ := h
  obtain ⟨N', hN', hSN', hc', hv', hk'⟩ := h'
  refine ⟨N ∩ N', hN.inter hN', subset_inter hSN hSN', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (hc.1.mono (sdiff_subset_sdiff_left inter_subset_left)).add
      (hc'.1.mono (sdiff_subset_sdiff_left inter_subset_right))
  · rw [map_add]
    exact (hc.2.mono inter_subset_left).add (hc'.2.mono inter_subset_right)
  · exact hv.1.add hv'.1
  · rw [map_add]
    exact hv.2.add hv'.2
  · rw [map_add, add_sub_add_comm]
    exact killsRelCycles_add (hk.mono inter_subset_left) (hk'.mono inter_subset_right)

/-- Extensions of germs scale. -/
theorem IsGermExtension.smul (t : ℂ) {u : singularCochain W ℂ a} {c : singularCochain W ℂ b}
    {v : singularCochain W ℂ n} (h : IsGermExtension u S c v) :
    IsGermExtension u S (t • c) (t • v) := by
  obtain ⟨N, hN, hSN, hc, hv, hk⟩ := h
  refine ⟨N, hN, hSN, ⟨hc.1.smul t, ?_⟩, ⟨hv.1.smul t, ?_⟩, ?_⟩
  · rw [map_smul]
    exact hc.2.smul t
  · rw [map_smul]
    exact hv.2.smul t
  · rw [map_smul, ← smul_sub]
    exact killsRelCycles_smul t hk

/-- Zero extends zero. -/
theorem isGermExtension_zero (u : singularCochain W ℂ a) :
    IsGermExtension u S (0 : singularCochain W ℂ b) (0 : singularCochain W ℂ n) :=
  ⟨univ, isOpen_univ, subset_univ _,
    ⟨isVanishingOn_zero _ _, by rw [map_zero]; exact isVanishingOn_zero _ _⟩,
    ⟨isVanishingOn_zero _ _, by rw [map_zero]; exact isVanishingOn_zero _ _⟩,
    killsRelCycles_of_isVanishingOn (by rw [map_zero, sub_zero]; exact isVanishingOn_zero _ _)⟩

variable {ι : Type} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)]

variable [Finite ι]

/-- The germs with extensions, null near the small set, form a subspace; on it a value killed by
the values on the pieces is a combination of them. -/
private theorem exists_coeff_of_ker {u : singularCochain W ℂ a} (z : singularChain W n)
    (r : ∀ i, C(Z i, W)) (zc : ∀ i, singularChain (Z i) b)
    (h : ∀ (c : singularCochain W ℂ b) v, IsGermExtension u S c v →
      (∃ N₁, IsOpen N₁ ∧ S ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ c) →
      (∀ i, Finsupp.linearCombination ℤ (singularCochainTransport ℂ (r i) b c) (zc i) = 0) →
      Finsupp.linearCombination ℤ v z = 0) :
    ∃ lam : ι → ℂ, ∀ (c : singularCochain W ℂ b) v, IsGermExtension u S c v →
      (∃ N₁, IsOpen N₁ ∧ S ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ c) →
      Finsupp.linearCombination ℤ v z =
        ∑ᶠ i, lam i * Finsupp.linearCombination ℤ (singularCochainTransport ℂ (r i) b c) (zc i)
    := by
  classical
  have := Fintype.ofFinite ι
  let V : Submodule ℂ (singularCochain W ℂ b × singularCochain W ℂ n) :=
    { carrier := {p | IsGermExtension u S p.1 p.2 ∧
        ∃ N₁, IsOpen N₁ ∧ S ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ p.1}
      zero_mem' := ⟨isGermExtension_zero u, univ, isOpen_univ, subset_univ _,
          killsRelCycles_of_isVanishingOn (isVanishingOn_zero _ _)⟩
      add_mem' := by
        rintro p p' ⟨he, M, hM, hSM, hn⟩ ⟨he', M', hM', hSM', hn'⟩
        exact ⟨he.add he', M ∩ M', hM.inter hM', subset_inter hSM hSM',
          killsRelCycles_add (hn.mono inter_subset_left) (hn'.mono inter_subset_right)⟩
      smul_mem' := by
        rintro t p ⟨he, M, hM, hSM, hn⟩
        exact ⟨he.smul t, M, hM, hSM, killsRelCycles_smul t hn⟩ }
  let K : V →ₗ[ℂ] ℂ := (evalChainCochain z).comp ((LinearMap.snd ℂ _ _).comp V.subtype)
  let L : ι → V →ₗ[ℂ] ℂ := fun i => (evalChainCochain (zc i)).comp
    ((singularCochainTransport ℂ (r i) b).comp ((LinearMap.fst ℂ _ _).comp V.subtype))
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (mem_span_of_iInf_ker_le_ker (L := L) (K := K) fun p hp =>
      LinearMap.mem_ker.2 (h p.1.1 p.1.2 p.2.1 p.2.2 fun i =>
        LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 hp i)))
  refine ⟨lam, fun c v hv hnull => ?_⟩
  have := LinearMap.congr_fun hlam ⟨(c, v), hv, hnull⟩
  rw [LinearMap.coe_sum, Finset.sum_apply] at this
  rw [finsum_eq_sum_of_fintype]
  exact this.symm

/-- An extension of a germ which is null near the support has the value zero on cycles. -/
theorem value_eq_zero_of_null (hS : IsClosed S) (hn : a + b = n) (ha : Even a)
    {u : singularCochain W ℂ a} (hu : IsRelCocycleOn S univ u) {c : singularCochain W ℂ b}
    {v : singularCochain W ℂ n} (hv : IsGermExtension u S c v) {N' : Set W} (hN' : IsOpen N')
    (hSN' : S ⊆ N') (hc : KillsRelCycles univ N' c) {z : singularChain W n}
    (hz : singularChainBoundary W n z = 0) : Finsupp.linearCombination ℤ v z = 0 := by
  subst hn
  obtain ⟨N, hN, hSN, -, hvS, hk⟩ := hv
  have hcup := killsRelCycles_cup_right ha hS (hu.mono (subset_univ N')) hc
  have h := killsRelCycles_add (hk.mono (inter_subset_left (t := N')))
    (hcup.mono (inter_subset_right (s := N)))
  rw [sub_add_cancel] at h
  exact killsRelCycles_univ_of_nhd hS hvS (hN.inter hN') (subset_inter hSN hSN') h z
    (mem_chainsIn_univ z) (hz ▸ Submodule.zero_mem _)

variable [T2Space W] [∀ i, CompactSpace (Z i)]

/-- **The combination**, for germs of positive degree. -/
theorem exists_coeff_of_cover (hS : IsCompact S) (hS₁ : IsClosed S₁) (hn : a + (b + 1) = n)
    (ha : Even a) {u : singularCochain W ℂ a} (hu : IsRelCocycleOn S univ u)
    {z : singularChain W n} (hz : singularChainBoundary W n z = 0)
    (r : ∀ i, C(Z i, W)) (hr : ∀ i p, r i p ∈ S) (hcov : ∀ x ∈ S, ∃ i p, r i p = x)
    (hinj : ∀ i j p p', r i p ∉ S₁ → r j p' = r i p → (⟨j, p'⟩ : Σ i, Z i) = ⟨i, p⟩)
    (hW : ∀ x ∈ S, IsAcyclicAt x) (hZ : ∀ p : Σ i, Z i, IsAcyclicAt p)
    (hexact : IsExactNear ((fun p : Σ i, Z i => r p.1 p.2) ⁻¹' (S ∩ S₁)) b)
    (zc : ∀ i, singularChain (Z i) (b + 1))
    (htop : ∀ i ψ, IsRelCocycleOn univ (univ : Set (Z i)) ψ →
      Finsupp.linearCombination ℤ ψ (zc i) = 0 → KillsRelCycles univ (univ : Set (Z i)) ψ) :
    ∃ lam : ι → ℂ, ∀ (c : singularCochain W ℂ (b + 1)) v, IsGermExtension u S c v →
      (∃ N₁, IsOpen N₁ ∧ S ∩ S₁ ⊆ N₁ ∧ KillsRelCycles univ N₁ c) →
      Finsupp.linearCombination ℤ v z = ∑ᶠ i, lam i *
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ (r i) (b + 1) c) (zc i) := by
  refine exists_coeff_of_ker z r zc ?_
  rintro c v hv ⟨N₁, hN₁, hSN₁, hk₁⟩ h0
  obtain ⟨N, hN, hSN, hc, -, -⟩ := id hv
  let f : C(Σ i, Z i, W) := ⟨fun p => r p.1 p.2, continuous_sigma fun i => (r i).continuous⟩
  have hfN : ∀ p, f p ∈ N := fun p => hSN (hr p.1 p.2)
  have hpull : ∀ {k : ℕ} {P : Type u} [TopologicalSpace P] (g : C(P, W)) (_ : ∀ p, g p ∈ N)
      {w : singularCochain W ℂ k}, IsRelCocycleOn univ N w →
      IsRelCocycleOn univ (univ : Set P) (singularCochainTransport ℂ g k w) := fun g hg w hw => by
    refine isRelCocycleOn_univ_iff.2 ?_
    rw [← singularCochainTransport_singularCoboundary]
    exact (isVanishingOn_transport g hw.2).mono fun p _ => hg p
  have hpiece : ∀ i, KillsRelCycles univ (range (Sigma.mk i : Z i → Σ i, Z i))
      (singularCochainTransport ℂ f (b + 1) c) := fun i => by
    have hk := htop i _ (hpull (r i) (fun p => hSN (hr i p)) hc) (h0 i)
    exact killsRelCycles_range_of_transport (⟨Sigma.mk i, continuous_sigmaMk⟩ : C(Z i, Σ i, Z i))
      IsEmbedding.sigmaMk (by rw [singularCochainTransport_comp]; exact hk)
  have hkill : KillsRelCycles univ univ (singularCochainTransport ℂ f (b + 1) c) := by
    classical
    have := Fintype.ofFinite ι
    have := killsRelCycles_biUnion_of_pairwiseDisjoint (fun i => isOpen_range_sigmaMk (i := i))
      (Finset.univ : Finset ι) (fun i _ j _ hij => disjoint_left.2 ?_)
      ((hpull f hfN hc).mono (subset_univ _)) fun i _ => hpiece i
    · rwa [show (⋃ i ∈ (Finset.univ : Finset ι), range (Sigma.mk i : Z i → Σ i, Z i)) = univ from
        eq_univ_of_forall fun p => mem_iUnion₂.2 ⟨p.1, Finset.mem_univ _, p.2, rfl⟩] at this
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hij (congrArg Sigma.fst hy).symm
  obtain ⟨N', hN', hSN', hk'⟩ := exists_killsRelCycles_of_pullback_germ f hS hS₁
    (fun x hx => by obtain ⟨i, p, hp⟩ := hcov x hx.1; exact ⟨⟨i, p⟩, hp⟩)
    (fun p q hp hq => hinj p.1 q.1 p.2 q.2 hp.2 hq) hW hZ hexact hN hSN hfN hc hN₁ hSN₁ hk₁ hkill
  exact value_eq_zero_of_null hS.isClosed hn ha hu hv hN' hSN' hk' hz

omit [∀ i, CompactSpace (Z i)] in
/-- **The combination**, for germs of degree zero on a finite support. -/
theorem exists_coeff_of_points (hS : IsCompact S) (hn : a + 0 = n) (ha : Even a)
    {u : singularCochain W ℂ a} (hu : IsRelCocycleOn S univ u)
    {z : singularChain W n} (hz : singularChainBoundary W n z = 0)
    (r : ∀ i, C(Z i, W)) (p : ∀ i, Z i) (hcov : ∀ x ∈ S, ∃ i, r i (p i) = x)
    (hW : ∀ x ∈ S, IsAcyclicAt x) :
    ∃ lam : ι → ℂ, ∀ (c : singularCochain W ℂ 0) v, IsGermExtension u S c v →
      Finsupp.linearCombination ℤ v z =
        ∑ᶠ i, lam i * c (SingularSimplex.vertexAt (r i (p i))) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ι → ℂ, ∀ (c : singularCochain W ℂ 0) v,
      IsGermExtension u S c v →
        (∃ N₁, IsOpen N₁ ∧ S ∩ (∅ : Set W) ⊆ N₁ ∧ KillsRelCycles univ N₁ c) →
        Finsupp.linearCombination ℤ v z = ∑ᶠ i, lam i * Finsupp.linearCombination ℤ
          (singularCochainTransport ℂ (r i) 0 c)
          (Finsupp.single (SingularSimplex.vertexAt (p i)) 1) := by
    refine exists_coeff_of_ker z r _ fun c v hv _ h0 => ?_
    obtain ⟨N, hN, hSN, hc, -, -⟩ := id hv
    have hloc : ∀ x ∈ S, ∃ M, IsOpen M ∧ x ∈ M ∧ IsVanishingOn c M := fun x hx => by
      obtain ⟨M, t, hM, hxM, -, ht⟩ := (hW x hx).exists_const N hN (hSN hx) c hc
      refine ⟨M, hM, hxM, ?_⟩
      have hv : ∀ y ∈ M, c (SingularSimplex.vertexAt y) = t := fun y hy => sub_eq_zero.1
        (ht (SingularSimplex.vertexAt y) fun s => by rw [toMap_vertexAt_apply]; exact hy)
      obtain ⟨i, rfl⟩ := hcov x hx
      have h1 := h0 i
      rw [Finsupp.linearCombination_single, one_smul, transport_vertexAt, hv _ hxM] at h1
      intro σ hσ
      simpa [h1] using ht σ hσ
    choose! M hM hxM hzero using hloc
    refine value_eq_zero_of_null hS.isClosed hn ha hu hv (N' := ⋃ x ∈ S, M x)
      (isOpen_biUnion fun x hx => hM x hx) (fun x hx => mem_biUnion hx (hxM x hx))
      (killsRelCycles_of_isVanishingOn fun σ hσ => ?_) hz
    obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (toMap_vertexAt_apply y default ▸ hσ default)
    exact hzero x hx _ fun s => by rw [toMap_vertexAt_apply]; exact hyx
  refine ⟨lam, fun c v hv => (hlam c v hv ⟨∅, isOpen_empty, by rw [inter_empty],
    killsRelCycles_empty _⟩).trans (finsum_congr fun i => ?_)⟩
  rw [Finsupp.linearCombination_single, one_smul, transport_vertexAt]

end StableMappingClass.Recon
