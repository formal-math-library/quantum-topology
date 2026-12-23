/-
Regular neighbourhoods in closed surfaces are unique up to isotopy.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Surface.Proofs.RegularNeighbourhood.Comparison
import Canon.Lemmas.Surface.Proofs.RegularNeighbourhood.Domains
import Canon.Surface.Wajnryb.Proofs.Transport

/-!
# Uniqueness of regular neighbourhoods

Two regular neighbourhoods of a connected set are pushed onto the same domain inside both, or both
are discs and are pushed onto the same small disc.

## Main results

* `Surface.IsRegularNeighbourhood.isotopic`: regular neighbourhoods of a connected subset of a
  closed oriented surface are isotopic.
* `Surface.IsChainNeighbourhood.isotopic`: the boundary circles of a neighbourhood of a chain of
  three curves are determined by the chain up to isotopy.
-/

open Set Function Topology HomologyTheories Metric
open scoped unitInterval

noncomputable section

namespace Surface

open FurtherProofs.InstantonKnot

section Uniqueness

variable {S : Type} [TopologicalSpace S] {g n : ℕ} {K N N' D : Set S}

/-- A disc retracts by deformation onto each of its points. -/
theorem IsOfType.isDeformationRetract_singleton {B : Type*} [TopologicalSpace B]
    (hB : IsOfType B 0 1 0) (p : B) : Topology.IsDeformationRetract {p} := by
  obtain ⟨e⟩ := hB.nonempty_homeomorph_closedBall
  have hmem : ∀ q : I × B, (1 - q.1 : ℝ) • (e q.2 : EuclideanSpace ℝ (Fin 2)) + (q.1 : ℝ) • e p ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun q =>
    convex_closedBall 0 1 (e q.2).2 (e p).2 (by linarith [q.1.2.2]) q.1.2.1 (by ring)
  refine ⟨ContinuousMap.const B p, fun x => rfl, ⟨{
    toFun := fun q => e.symm ⟨_, hmem q⟩
    continuous_toFun := e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp
    prop' := fun t x hx => ?_ }⟩⟩
  obtain rfl : x = p := hx
  simp [← add_smul]

/-- The boundary circles of a regular neighbourhood, parametrised. -/
theorem IsRegularNeighbourhood.exists_circles {X : Type*} [TopologicalSpace X] {N K : Set X}
    (h : IsRegularNeighbourhood N K) : ∃ (n : ℕ) (b : Fin n → Circle → X),
      (∀ k, IsEmbedding (b k)) ∧ (Pairwise fun k l => Disjoint (range (b k)) (range (b l))) ∧
      frontier N = ⋃ k, range (b k) := by
  obtain ⟨-, -, -, ⟨n, b, hb, hbd, hfr⟩, -⟩ := h
  choose γ hγ hγb using hb
  refine ⟨n, γ, hγ, fun k l hkl => ?_, ?_⟩
  · show Disjoint (range (γ k)) (range (γ l))
    rw [hγb, hγb]
    exact hbd hkl
  · simp only [hγb, hfr]

/-- **Discs shrink.**  A disc is isotopic to each small disc inside it. -/
theorem isotopic_of_disc (hS : IsOfType S g 0 0) (hNd : IsOfType N 0 1 0) (hN : IsClosed N)
    (hreg : closure (interior N) = N) {b : Fin n → Circle → S} (hb : ∀ k, IsEmbedding (b k))
    (hbd : Pairwise fun k l => Disjoint (range (b k)) (range (b l)))
    (hfr : frontier N = ⋃ k, range (b k)) {β : Unit → Circle × ℝ → S} (hD : IsCollaredDomain D β)
    (hDN : D ⊆ interior N) : IsotopicWithCompactSupport N D := by
  obtain ⟨p, hp⟩ := hD.isConnected.nonempty
  have hret : Topology.IsDeformationRetract (Subtype.val ⁻¹' {p} : Set N) := by
    convert! hNd.isDeformationRetract_singleton ⟨p, interior_subset (hDN hp)⟩ using 1
    ext x
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  obtain ⟨P, hP⟩ := exists_isRegionPieces hS isConnected_singleton hret hN hreg hb hbd hfr hD
    (singleton_subset_iff.2 hp) hDN
  have hfill : filledDomain D P = D := by
    refine union_eq_left.2 (iUnion₂_subset fun i hi => ?_)
    obtain ⟨δ, -, -, hδb, -⟩ := BordismPresentation.Markings.exists_boundary_circles hNd
    have hx : (δ 0 1 : S) ∈ frontier N := (image_not_isPlanarAt_eq_frontier hN fun x _ =>
      isPlanarAt_of_isOfType hS x).subset ⟨_, hδb 0 1, rfl⟩
    rcases hP.eq_union.subset (δ 0 1).2 with h | h
    · exact absurd (hDN h) hx.2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain rfl : j = i := Subsingleton.elim _ _
      exact absurd (hDN (hi ⟨subset_closure hj, fun h' => hx.2 (interior_mono (hP.subset j) h')⟩))
        hx.2
  exact hfill ▸ hP.isotopic_filledDomain hS hN hreg hb hbd hfr hD hDN

/-- Two spaces that retract by deformation onto the same set are contractible together. -/
theorem contractibleSpace_of_isDeformationRetract
    (hret : Topology.IsDeformationRetract (Subtype.val ⁻¹' K : Set N))
    (hret' : Topology.IsDeformationRetract (Subtype.val ⁻¹' K : Set N')) (hKN : K ⊆ N)
    (hKN' : K ⊆ N') [ContractibleSpace N'] : ContractibleSpace N := by
  obtain ⟨r, hr, hH⟩ := hret
  obtain ⟨r', hr', ⟨H'⟩⟩ := hret'
  let ρ : C(N, N') := ⟨fun x => ⟨r x, hKN' (hr x)⟩, by fun_prop⟩
  let ι : C(N', N) := ⟨fun x => ⟨r' x, hKN (hr' x)⟩, by fun_prop⟩
  have h1 : ι.comp ρ = r := ContinuousMap.ext fun x =>
    Subtype.ext (congrArg (fun y : N' => (y : S)) (H'.fst_eq_snd (show ρ x ∈ _ from hr x)).symm)
  obtain ⟨y, hy⟩ := ((id_nullhomotopic N').comp_left ρ).comp_right ι
  exact (contractible_iff_id_nullhomotopic N).2 ⟨y, hH.homotopic.trans (h1 ▸ hy)⟩

/-- A contractible domain of a closed surface is a disc. -/
theorem isOfType_of_contractibleSpace (hS : IsOfType S g 0 0) (hN : IsClosed N)
    (hreg : closure (interior N) = N) {b : Fin n → Circle → S} (hb : ∀ k, IsEmbedding (b k))
    (hbd : Pairwise fun k l => Disjoint (range (b k)) (range (b l)))
    (hfr : frontier N = ⋃ k, range (b k)) [ContractibleSpace N] : IsOfType N 0 1 0 := by
  obtain ⟨h, hh, -⟩ := exists_isOfType_of_frontier hS hN
    (isConnected_iff_connectedSpace.2 inferInstance) hreg hb hbd hfr
  have h1 := hh.eulerCharacteristic_eq_of_compact.2
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace] at h1
  obtain ⟨rfl, rfl⟩ : h = 0 ∧ n = 1 := by omega
  exact hh

/-- Uniqueness for surfaces in the lowest universe. -/
private theorem isotopic_aux (hS : IsOfType S g 0 0) (hK : IsConnected K)
    (h : IsRegularNeighbourhood N K) (h' : IsRegularNeighbourhood N' K) :
    IsotopicWithCompactSupport N N' := by
  have := hS.t2Space
  obtain ⟨n, b, hb, hbd, hfr⟩ := h.exists_circles
  obtain ⟨n', b', hb', hbd', hfr'⟩ := h'.exists_circles
  obtain ⟨hNc, hKN, hreg, -, hret, -⟩ := h
  obtain ⟨hNc', hKN', hreg', -, hret', -⟩ := h'
  have hN := hNc.isClosed
  have hN' := hNc'.isClosed
  have hconn' : IsConnected N' := ⟨hK.nonempty.mono (hKN'.trans interior_subset),
    isPreconnected_of_isDeformationRetract hret' hK.isPreconnected (hKN'.trans interior_subset)⟩
  have hconn : IsConnected N := ⟨hK.nonempty.mono (hKN.trans interior_subset),
    isPreconnected_of_isDeformationRetract hret hK.isPreconnected (hKN.trans interior_subset)⟩
  have hKc : IsCompact K := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 hNc
    obtain ⟨r, hr, ⟨H⟩⟩ := id hret
    have h1 : (Subtype.val ⁻¹' K : Set N) = {x | r x = x} := by
      ext x
      exact ⟨fun hx => (H.fst_eq_snd hx).symm, fun hx => hx ▸ hr x⟩
    have h2 : IsCompact (Subtype.val ⁻¹' K : Set N) :=
      h1 ▸ (isClosed_eq r.continuous continuous_id).isCompact
    have h3 := h2.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 (hKN.trans interior_subset)] at h3
  obtain ⟨V, hV, hKV, hVN, hnull⟩ := exists_isOpen_nullhomotopic hret hKN hKN'
  obtain ⟨V', hV', hKV', hVN', hnull'⟩ := exists_isOpen_nullhomotopic hret' hKN' hKN
  obtain ⟨D, κ, hκ, β, hKD, hDV, hD⟩ := exists_isCollaredDomain_between hS hKc hK (hV.inter hV')
    (subset_inter hKV hKV')
  have hDN : D ⊆ interior N := fun x hx => hVN (hDV hx).1
  have hDN' : D ⊆ interior N' := fun x hx => hVN' (hDV hx).2
  obtain ⟨P, hP⟩ := exists_isRegionPieces hS hK hret hN hreg hb hbd hfr hD hKD hDN
  obtain ⟨P', hP'⟩ := exists_isRegionPieces hS hK hret' hN' hreg' hb' hbd' hfr' hD hKD hDN'
  by_cases hall : ∀ i, frontier (P i) ⊆ D ↔ frontier (P' i) ⊆ D
  · have hpre : ∀ {N : Set S} {n} {b : Fin n → Circle → S} {P : κ → Set S},
        IsRegionPieces N D β b P → ∀ i, IsPreconnected (P i) := fun hP i => by
      have : PathConnectedSpace _ := (hP.isOfType i).elim (·.1.pathConnectedSpace)
        fun ⟨_, h, _⟩ => h.pathConnectedSpace
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    have hfill : filledDomain D P = filledDomain D P' := by
      have h1 : ∀ i, frontier (P i) ⊆ D → P i = P' i := fun i hi =>
        (hP.subset_of_frontier hP' hD hDN' (hpre hP i) ((hall i).1 hi)).antisymm
          (hP'.subset_of_frontier hP hD hDN (hpre hP' i) hi)
      refine congrArg (D ∪ ·) (iUnion_congr fun i => ?_)
      by_cases hi : frontier (P i) ⊆ D
      · simp [(hall i).1 hi, h1 i hi]
      · simp [hi, (hall i).not.1 hi]
    exact (hP.isotopic_filledDomain hS hN hreg hb hbd hfr hD hDN).trans
      (hfill ▸ (hP'.isotopic_filledDomain hS hN' hreg' hb' hbd' hfr' hD hDN').symm)
  · -- both neighbourhoods are discs
    obtain ⟨hNd, hNd'⟩ : IsOfType N 0 1 0 ∧ IsOfType N' 0 1 0 := by
      push Not at hall
      obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hall
      · have hd := hP.isOfType_of_disc hS hfr hP' hN' hconn' hreg' hb' hbd' hfr' hD hDN hDN'
          (fun c c' hcc hc => hnull c c' hcc fun z => (hDV (hc z)).1) h1 h2
        have := hd.contractibleSpace
        have := contractibleSpace_of_isDeformationRetract hret hret' (hKN.trans interior_subset)
          (hKN'.trans interior_subset)
        exact ⟨isOfType_of_contractibleSpace hS hN hreg hb hbd hfr, hd⟩
      · have hd := hP'.isOfType_of_disc hS hfr' hP hN hconn hreg hb hbd hfr hD hDN' hDN
          (fun c c' hcc hc => hnull' c c' hcc fun z => (hDV (hc z)).2) h2 h1
        have := hd.contractibleSpace
        have := contractibleSpace_of_isDeformationRetract hret' hret (hKN'.trans interior_subset)
          (hKN.trans interior_subset)
        exact ⟨hd, isOfType_of_contractibleSpace hS hN' hreg' hb' hbd' hfr'⟩
    obtain ⟨x, hx⟩ := hK.nonempty
    obtain ⟨E, β', -, hEO, hE⟩ := exists_isCollaredDomain_disc hS
      (isOpen_interior.inter isOpen_interior) (show x ∈ interior N ∩ interior N' from
        ⟨hKN hx, hKN' hx⟩)
    exact (isotopic_of_disc hS hNd hN hreg hb hbd hfr hE (hEO.trans inter_subset_left)).trans
      (isotopic_of_disc hS hNd' hN' hreg' hb' hbd' hfr' hE (hEO.trans inter_subset_right)).symm

end Uniqueness

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {a b c d e d' e' N N' K : Set S}

/-- **Regular neighbourhoods are unique up to isotopy.**  In a closed oriented surface any two
regular neighbourhoods of a connected set are isotopic. -/
theorem IsRegularNeighbourhood.isotopic (hS : IsOfType S g 0 0)
    (hK : IsConnected K) (h : IsRegularNeighbourhood N K) (h' : IsRegularNeighbourhood N' K) :
    IsotopicWithCompactSupport N N' := by
  obtain ⟨f⟩ := hS.nonempty_homeomorph_standard
  have h1 := isotopic_aux (hS.of_homeomorph f)
    (hK.image f f.continuous.continuousOn) (h.image_homeomorph f) (h'.image_homeomorph f)
  simpa [image_image] using h1.image f.symm

/-- **The boundary circles of a chain neighbourhood** are determined by the chain up to isotopy:
two neighbourhoods of one chain of three curves are isotopic, and so are their boundary circles, in
one of the two orders. -/
theorem IsChainNeighbourhood.isotopic (hS : IsOfType S g 0 0)
    (h : IsChainNeighbourhood a b c d e N) (h' : IsChainNeighbourhood a b c d' e' N') :
    IsotopicWithCompactSupport N N' ∧
      (IsotopicWithCompactSupport d d' ∧ IsotopicWithCompactSupport e e' ∨
        IsotopicWithCompactSupport d e' ∧ IsotopicWithCompactSupport e d') := by
  have := hS.t2Space
  have hcurve : ∀ {x : Set S}, IsSimpleClosedCurve x → IsConnected x ∧ IsClosed x := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨isConnected_range hγ.continuous, (isCompact_range hγ.continuous).isClosed⟩
  have hmeet : ∀ {x y : Set S}, CrossOnce x y → (x ∩ y).Nonempty := by
    rintro x y ⟨φ, -, hφ, -⟩
    exact hφ ▸ singleton_nonempty _
  have ha := (hcurve (h.isCurveChain.isSimpleClosedCurve 0)).1
  have hb := (hcurve (h.isCurveChain.isSimpleClosedCurve 1)).1
  have hc := (hcurve (h.isCurveChain.isSimpleClosedCurve 2)).1
  have hK : IsConnected (a ∪ b ∪ c) :=
    (ha.union (hmeet (h.isCurveChain.crossOnce 0 1 rfl)) hb).union
      ((hmeet (h.isCurveChain.crossOnce 1 2 rfl)).mono fun x hx => ⟨.inr hx.1, hx.2⟩) hc
  have hiso := h.isRegularNeighbourhood.isotopic hS hK h'.isRegularNeighbourhood
  refine ⟨hiso, ?_⟩
  obtain ⟨f, hf, hf0, hfs, hfN⟩ := hiso
  have hmove : ∀ x : Set S, IsotopicWithCompactSupport x (f 1 '' x) :=
    fun x => ⟨f, hf, hf0, hfs, rfl⟩
  have hfr : f 1 '' d ∪ f 1 '' e = d' ∪ e' := by
    rw [← image_union, ← h.frontier_eq, ← h'.frontier_eq, ← hfN, (f 1).image_frontier]
  have hd' := hcurve h'.isSimpleClosedCurve_fst
  have he' := hcurve h'.isSimpleClosedCurve_snd
  have himage : ∀ {x : Set S}, IsSimpleClosedCurve x → IsSimpleClosedCurve (f 1 '' x) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨f 1 ∘ γ, (f 1).isEmbedding.comp hγ, range_comp _ _⟩
  have key : ∀ {x : Set S}, IsSimpleClosedCurve x → f 1 '' x ⊆ d' ∪ e' →
      f 1 '' x = d' ∨ f 1 '' x = e' := fun hx hsub =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hcurve (himage hx)).1.isPreconnected d' e'
      hd'.2 he'.2 hsub (by rw [h'.disjoint_boundary.inter_eq, inter_empty])).imp
      (Annulus.eq_of_subset h'.isSimpleClosedCurve_fst (himage hx))
      (Annulus.eq_of_subset h'.isSimpleClosedCurve_snd (himage hx))
  have hne : f 1 '' d ≠ f 1 '' e := fun h1 => by
    have h2 := h.disjoint_boundary
    rw [(f 1).injective.image_injective h1, disjoint_self] at h2
    exact (hcurve h.isSimpleClosedCurve_snd).1.nonempty.ne_empty h2
  have hd := key h.isSimpleClosedCurve_fst (subset_union_left.trans hfr.subset)
  have he := key h.isSimpleClosedCurve_snd (subset_union_right.trans hfr.subset)
  rcases hd with hd | hd <;> rcases he with he | he
  · exact absurd (hd.trans he.symm) hne
  · exact .inl ⟨hd ▸ hmove d, he ▸ hmove e⟩
  · exact .inr ⟨hd ▸ hmove d, he ▸ hmove e⟩
  · exact absurd (hd.trans he.symm) hne

end Surface
