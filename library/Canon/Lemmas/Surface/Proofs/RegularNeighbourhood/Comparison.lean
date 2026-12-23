/-
Two regular neighbourhoods of a set compared along a domain inside both.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.BoundaryLoops
import Canon.Lemmas.Surface.Proofs.RegularNeighbourhood.Annuli

/-!
# Comparison of two neighbourhoods

Let `D` be a collared domain around a connected set inside two regular neighbourhoods of it.  If
both have a disc beyond a band of `D` it is the same disc.  If one has a disc and the other an
annulus, the circle of the band is null-homotopic in the first neighbourhood, hence in the second
one, which is therefore a disc.

## Main results

* `Surface.IsRegionPieces.subset_of_frontier`: the discs agree.
* `Surface.exists_isOpen_nullhomotopic`: loops near the set are null-homotopic in both
  neighbourhoods together.
* `Surface.IsOfType.eq_of_nullhomotopic`: a boundary circle that is null-homotopic bounds a disc.
* `Surface.IsRegionPieces.isOfType_of_disc`: the neighbourhood with the annulus is a disc.
-/

open Set Function Topology HomologyTheories
open scoped unitInterval

noncomputable section

namespace Surface

open FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] {g n n' : ℕ} {K N N' D : Set S} {κ : Type}
  {β : κ → Circle × ℝ → S} {b : Fin n → Circle → S} {b' : Fin n' → Circle → S} {P P' : κ → Set S}

/-- **Discs beyond a band agree.** -/
theorem IsRegionPieces.subset_of_frontier [Finite κ] (hP : IsRegionPieces N D β b P)
    (hP' : IsRegionPieces N' D β b' P') (hD : IsCollaredDomain D β) (hDN' : D ⊆ interior N') {i : κ}
    (hc : IsPreconnected (P i)) (h : frontier (P' i) ⊆ D) : P i ⊆ P' i := by
  -- the part of the piece in the other one is open in it
  have hopen : ∀ x ∈ P i ∩ P' i, ∃ O : Set S, IsOpen O ∧ x ∈ O ∧ P i ∩ O ⊆ P' i := by
    rintro x ⟨hx, hx'⟩
    by_cases hxi : x ∈ interior (P' i)
    · exact ⟨_, isOpen_interior, hxi, inter_subset_right.trans interior_subset⟩
    · obtain ⟨z, rfl⟩ := (hP'.inter_eq i).subset ⟨hx', h ⟨subset_closure hx', hxi⟩⟩
      refine ⟨_, isOpen_interior, hP'.mem_interior hD hDN' i z, fun y hy => ?_⟩
      exact (interior_subset hy.2).elim (fun hyD => ((hP'.inter_eq i).superset
        ((hP.inter_eq i).subset ⟨hy.1, hyD⟩)).1) id
  choose! O hO hxO hOP using hopen
  have h1 := isPreconnected_iff_subset_of_disjoint.1 hc (⋃ x ∈ P i ∩ P' i, O x) (P' i)ᶜ
    (isOpen_biUnion hO) (hP'.isClosed i).isOpen_compl (fun x hx => by
      by_cases hx' : x ∈ P' i
      · exact .inl (mem_biUnion ⟨hx, hx'⟩ (hxO x ⟨hx, hx'⟩))
      · exact .inr hx') (by
      ext y
      refine ⟨fun hy => ?_, False.elim⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy.2.1
      exact hy.2.2 (hOP x hx ⟨hy.1, hyx⟩))
  rcases h1 with h1 | h1
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (h1 hy)
    exact hOP x hx ⟨hy, hyx⟩
  · exact absurd (hP'.circle_mem i 1) (h1 (hP.circle_mem i 1))

/-- **Loops near the retract.**  Near a set onto which two neighbourhoods retract, a loop that is
null-homotopic in the first one is null-homotopic in the second one. -/
theorem exists_isOpen_nullhomotopic [T2Space S]
    (hret : Topology.IsDeformationRetract (Subtype.val ⁻¹' K : Set N)) (hKN : K ⊆ interior N)
    (hKN' : K ⊆ interior N') : ∃ V : Set S, IsOpen V ∧ K ⊆ V ∧ V ⊆ interior N ∧
      ∀ (c : C(Circle, N)) (c' : C(Circle, N')), (∀ z, (c z : S) = c' z) → (∀ z, (c z : S) ∈ V) →
        c.Nullhomotopic → c'.Nullhomotopic := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hret
  have hH : Continuous fun p : I × N => (H p : S) := continuous_subtype_val.comp H.continuous
  let V₁ : Set N := {x | ∀ t, (H (t, x) : S) ∈ interior N'}
  have hV₁ : IsOpen V₁ := by
    have h1 : IsClosed (Prod.snd '' {p : I × N | (H p : S) ∉ interior N'}) :=
      isClosedMap_snd_of_compactSpace _ (isOpen_interior.preimage hH).isClosed_compl
    convert! h1.isOpen_compl using 1
    ext x
    simp [V₁]
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 hV₁
  refine ⟨O ∩ interior N, hO.inter isOpen_interior, fun x hx => ⟨?_, hKN hx⟩, inter_subset_right,
    fun c c' hcc hcV hnull => ?_⟩
  · have h1 : (⟨x, interior_subset (hKN hx)⟩ : N) ∈ V₁ := fun t => by
      rw [H.eq_fst t hx]
      exact hKN' hx
    exact hOV.superset h1
  · have hmem : ∀ z t, (H (t, c z) : S) ∈ interior N' := fun z t => hOV.subset (hcV z).1 t
    let ρ : C(N, N') := ⟨fun x => ⟨r x, interior_subset (hKN' (hr x))⟩, by fun_prop⟩
    have h1 : c'.Homotopic (ρ.comp c) := ⟨{
      toFun := fun p => ⟨H (p.1, c p.2), interior_subset (hmem _ _)⟩
      continuous_toFun := (hH.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [hcc])
      map_one_left := fun z => Subtype.ext (by simp [ρ]) }⟩
    obtain ⟨y, hy⟩ := hnull.comp_right ρ
    exact ⟨y, h1.trans hy⟩

/-- **A boundary circle that is null-homotopic bounds a disc.** -/
theorem IsOfType.eq_of_nullhomotopic {B : Type*} [TopologicalSpace B] {h n : ℕ}
    (hB : IsOfType B h n 0) {c : C(Circle, B)} (hc : Injective c) (hcb : ∀ z, ¬ IsPlanarAt (c z))
    (hnull : c.Nullhomotopic) : h = 0 ∧ n = 1 := by
  have := hB.t2Space
  obtain ⟨δ, hδ, hδi, hδb, hδd, hδcov⟩ := BordismPresentation.Markings.exists_boundary_circles hB
  obtain ⟨i, hi⟩ := BordismPresentation.Markings.exists_range_eq_of_subset_iUnion hδ hδi hδd
    c.continuous hc (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨i, w, hw⟩ := hδcov _ (hcb z)
      exact mem_iUnion.2 ⟨i, w, hw.symm⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hB (fun k => ⟨δ k, hδ k⟩) hδi hδb hδd
    (c 1)
  obtain ⟨ε, y, hy, hyw⟩ := hΦ i
  -- the circle of the family runs along the given one
  let e := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let φ : C(Circle, Circle) := ⟨fun z => e.symm ⟨δ i z, hi.superset (mem_range_self z)⟩,
    e.symm.continuous.comp ((hδ i).subtype_mk _)⟩
  have hφ : c.comp φ = ⟨δ i, hδ i⟩ := ContinuousMap.ext fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨δ i z, hi.superset (mem_range_self z)⟩)
  have h1 := hy.eq_one_iff_nullhomotopic.2 (hφ ▸ hnull.comp_left φ)
  rw [h1, map_one] at hyw
  by_contra hne
  refine StatementNotions.OpenModuli.peripheralWord_ne_one (g := h) (m := m) (by omega) i ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hyw.symm
  · simpa using hyw.symm

/-- A disc is contractible. -/
theorem IsOfType.contractibleSpace {B : Type*} [TopologicalSpace B] (hB : IsOfType B 0 1 0) :
    ContractibleSpace B := by
  obtain ⟨e⟩ := hB.nonempty_homeomorph_closedBall
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact e.toHomotopyEquiv.contractibleSpace

/-- **A disc beyond a band of one neighbourhood and an annulus of the other one** occur together
only when the second neighbourhood is a disc. -/
theorem IsRegionPieces.isOfType_of_disc (hS : IsOfType S g 0 0) (hP : IsRegionPieces N D β b P)
    (hfr : frontier N = ⋃ k, range (b k))
    (hP' : IsRegionPieces N' D β b' P') (hN' : IsClosed N') (hNc' : IsConnected N')
    (hreg' : closure (interior N') = N') (hb' : ∀ k, IsEmbedding (b' k))
    (hbd' : Pairwise fun k l => Disjoint (range (b' k)) (range (b' l)))
    (hfr' : frontier N' = ⋃ k, range (b' k)) (hD : IsCollaredDomain D β) (hDN : D ⊆ interior N)
    (hDN' : D ⊆ interior N')
    (hnull : ∀ (c : C(Circle, N)) (c' : C(Circle, N')), (∀ z, (c z : S) = c' z) →
      (∀ z, (c z : S) ∈ D) → c.Nullhomotopic → c'.Nullhomotopic) {i : κ}
    (hi : frontier (P i) ⊆ D) (hi' : ¬ frontier (P' i) ⊆ D) : IsOfType N' 0 1 0 := by
  have hcD : ∀ z, β i (z, 0) ∈ D := fun z => (hD.mem_iff i z 0).2 le_rfl
  have hcont : Continuous fun z : Circle => β i (z, 0) :=
    (hD.isOpenEmbedding i).continuous.comp (by fun_prop)
  have := ((hP.isOfType i).resolve_right fun ⟨k, _, h⟩ =>
    (hfr.superset (mem_iUnion.2 ⟨k, 1, rfl⟩)).2
      (hDN (hi (h.superset (.inr (mem_range_self 1)))))).1.contractibleSpace
  -- the circle of the band is null-homotopic in the first neighbourhood, hence in the second
  let c₀ : C(Circle, P i) := ⟨fun z => ⟨β i (z, 0), hP.circle_mem i z⟩, hcont.subtype_mk _⟩
  let c' : C(Circle, N') := ⟨fun z => ⟨β i (z, 0), interior_subset (hDN' (hcD z))⟩,
    hcont.subtype_mk _⟩
  have h1 : c'.Nullhomotopic := hnull ((ContinuousMap.inclusion (hP.subset i)).comp c₀) c'
    (fun z => rfl) hcD (((id_nullhomotopic (P i)).comp_left c₀).comp_right _)
  -- and so is the other end of the annulus
  obtain ⟨k, -, F, ε, δ, hF0, hF1⟩ := hP'.exists_annulus hS hb' hfr' hD hDN' hi'
  have hF : Continuous fun p => (F p : S) := continuous_subtype_val.comp F.continuous
  let d : C(Circle, N') := ⟨fun z => ⟨F (z, 1), hP'.subset i (F (z, 1)).2⟩,
    (hF.comp (by fun_prop)).subtype_mk _⟩
  have h2 : d.Nullhomotopic := by
    obtain ⟨y, hy⟩ := h1.comp_left (⟨fun z => z ^ (ε : ℤ), continuous_zpow _⟩ : C(Circle, Circle))
    exact ⟨y, ContinuousMap.Homotopic.trans ⟨{
      toFun := fun p => ⟨F (p.2, unitInterval.symm p.1), hP'.subset i (F _).2⟩
      continuous_toFun := (hF.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [d])
      map_one_left := fun z => Subtype.ext (by simp [c', hF0]) }⟩ hy⟩
  obtain ⟨h, hh, -⟩ := exists_isOfType_of_frontier hS hN' hNc' hreg' hb' hbd' hfr'
  obtain ⟨rfl, rfl⟩ := hh.eq_of_nullhomotopic (c := d) (fun z w hzw => congrArg Prod.fst
    (F.injective (Subtype.ext (show (F (z, 1) : S) = F (w, 1) from
      congrArg (fun x : N' => (x : S)) hzw))))
    (fun z => by
      obtain ⟨w, hw, hwz⟩ := (image_not_isPlanarAt_eq_frontier hN' fun x _ =>
        isPlanarAt_of_isOfType hS x).symm.subset
          (hfr'.superset (mem_iUnion.2 ⟨k, z ^ (δ : ℤ), (hF1 z).symm⟩))
      rwa [← show w = d z from Subtype.ext hwz]) h2
  exact hh

end Surface
