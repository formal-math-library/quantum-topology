/-
A closure that stops short gives normal coordinates of positive Euler characteristic.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellDictionary
import Canon.Lemmas.NormalSurfaces.Closing.Basic
import Canon.Lemmas.NormalSurfaces.Closing.Cluster
import Canon.Lemmas.NormalSurfaces.Shrink.Full
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# When a gluing does not close

Let `K` be a set of edges from which neither move is possible and that is not everything.  The
discs around the clusters that `K` makes in every tetrahedron solve the matching equations and,
in a connected gluing with spherical vertices, have Euler characteristic two plus the faces in
`K` that were not spent, less twice the tetrahedra in `K`.  The latter are at most half the
former: otherwise two sets of such tetrahedra would differ by one whose boundary is carried by
spent faces, and the edge added last in it would have odd incidence.

## Main results

* `NormalSurfaces.exists_eulerCharacteristic_pos_of_not_closes`: the normal coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The edges of a tetrahedron that lie in a set, as a relation on its corners. -/
noncomputable def cornerRelation (K : Set g.EndPair) (t : Fin n) (i j : Fin 4) : Bool :=
  open scoped Classical in decide (i = j ∨ g.endPair (t, i, j) ∈ K)

/-- The coordinates of the boundary of a neighbourhood of a set of edges. -/
noncomputable def neighbourhoodCoordinates (K : Set g.EndPair) (p : Fin n × Fin 10) : ℕ :=
  clusterVector (cornerRelation g K p.1) p.2

variable {g}

/-- Faces all whose edges lie in the set. -/
noncomputable def edgeFaces (g : TetrahedralGluing (Fin n)) (K : Set g.EndPair) :
    Finset (Fin n × Fin 4) :=
  Finset.univ.filter fun f => ∀ i j, i ≠ f.2 → j ≠ f.2 → cornerRelation g K f.1 i j = true

/-- Tetrahedra all whose edges lie in the set. -/
noncomputable def edgeTetrahedra (g : TetrahedralGluing (Fin n)) (K : Set g.EndPair) :
    Finset (Fin n) :=
  Finset.univ.filter fun t => fullFaces (cornerRelation g K t) = 4

/-- What the relation on the corners says. -/
theorem cornerRelation_iff {K : Set g.EndPair} {t : Fin n} {i j : Fin 4} :
    cornerRelation g K t i j = true ↔ i = j ∨ g.endPair (t, i, j) ∈ K := by
  simp [cornerRelation]

/-- The edges of a grown set from which no face move starts are clusters in each tetrahedron. -/
theorem isClusterRelation_cornerRelation {K : Set g.EndPair} (hK : GrownEdges g K)
    (hface : ∀ t i j k, i ≠ j → j ≠ k → i ≠ k → g.endPair (t, i, j) ∈ K →
      g.endPair (t, j, k) ∈ K → g.endPair (t, i, k) ∈ K) (t : Fin n) :
    IsClusterRelation (cornerRelation g K t) := by
  refine ⟨fun a => cornerRelation_iff.2 (Or.inl rfl), fun a b => ?_, fun a b c hab hbc => ?_⟩
  · rw [Bool.eq_iff_iff, cornerRelation_iff, cornerRelation_iff]
    exact ⟨fun h => h.imp Eq.symm hK.reverse_mem, fun h => h.imp Eq.symm hK.reverse_mem⟩
  · rw [cornerRelation_iff] at hab hbc ⊢
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    by_cases hac : a = c
    · exact Or.inl hac
    · refine Or.inr (hface t a b c (fun e => ?_) (fun e => ?_) hac hab hbc)
      · exact hK.tail_ne hab (by rw [g.tail_endPair, ← e])
      · exact hK.tail_ne hbc (by rw [g.tail_endPair, ← e])

/-- The neighbourhood coordinates have the arcs of the clusters. -/
theorem arcSum_neighbourhoodCoordinates {K : Set g.EndPair}
    (hE : ∀ t, IsClusterRelation (cornerRelation g K t)) (t : Fin n) (a b : Fin 4) :
    arcSum (neighbourhoodCoordinates g K) (t, a) b = clusterArcs (cornerRelation g K t) a b :=
  sum_arcNumber_clusterVector (hE t) a b

/-- Arcs around clusters are the same on both sides of a face. -/
theorem clusterArcs_map {E E' : Fin 4 → Fin 4 → Bool} (σ : Equiv.Perm (Fin 4)) {a : Fin 4}
    (h : ∀ i j, i ≠ a → j ≠ a → E' (σ i) (σ j) = E i j) (b : Fin 4) :
    clusterArcs E' (σ a) (σ b) = clusterArcs E a b := by
  unfold clusterArcs
  rcases eq_or_ne a b with rfl | hab
  · simp
  rw [if_neg hab, if_neg (σ.injective.ne hab)]
  congr 1
  · refine if_congr ⟨fun H c hca hcb => ?_, fun H c hca hcb => ?_⟩ rfl rfl
    · rw [← h b c hab.symm hca]
      exact H _ (σ.injective.ne hca) (σ.injective.ne hcb)
    · obtain ⟨c, rfl⟩ := σ.surjective c
      rw [σ.injective.ne_iff] at hca hcb
      rw [h b c hab.symm hca]
      exact H c hca hcb
  · refine if_congr ⟨fun H c d hca hcb hda hdb => ?_, fun H c d hca hcb hda hdb => ?_⟩ rfl rfl
    · rw [← h c d hca hda, ← h b c hab.symm hca]
      exact H _ _ (σ.injective.ne hca) (σ.injective.ne hcb) (σ.injective.ne hda)
        (σ.injective.ne hdb)
    · obtain ⟨c, rfl⟩ := σ.surjective c
      obtain ⟨d, rfl⟩ := σ.surjective d
      rw [σ.injective.ne_iff] at hca hcb hda hdb
      rw [h c d hca hda, h b c hab.symm hca]
      exact H c d hca hcb hda hdb

/-- The vertices of a gluing with spherical vertices: twice the oriented edges less four times
the vertices is four times the tetrahedra. -/
theorem two_mul_ncard_edges (hsph : ∀ v, g.tail v = v → g.IsSphericalVertex v) :
    2 * {C : g.EndPair | g.tail C ≠ C}.ncard =
      4 * n + 4 * {v : g.EndPair | g.tail v = v}.ncard := by
  classical
  have := Fintype.ofFinite g.EndPair
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have htail : ∀ C : g.EndPair, g.tail (g.tail C) = g.tail C := fun C => by
    obtain ⟨x, rfl⟩ := g.exists_endPair C
    rfl
  have hV : ∀ v ∈ {v : g.EndPair | g.tail v = v}.toFinset,
      2 * ({C : g.EndPair | g.tail C ≠ C}.toFinset.filter fun C => g.tail C = v).card =
        (Finset.univ.filter fun c : Fin n × Fin 4 => g.endPair (c.1, c.2, c.2) = v).card + 4 := by
    intro v hv
    have h := hsph v (by simpa using hv)
    rw [IsSphericalVertex, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    refine Eq.trans (congrArg (2 * ·) (congrArg Finset.card ?_)) h
    ext C
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun e => h1 (h2.trans e.symm)⟩,
      fun ⟨h1, h2⟩ => ⟨fun e => h2 (e.symm.trans h1), h1⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := g.tail) (t := {v : g.EndPair | g.tail v = v}.toFinset)
    (fun C _ => by simp [htail]), Finset.mul_sum, Finset.sum_congr rfl hV, Finset.sum_add_distrib,
    ← Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n × Fin 4)))
      (f := fun c => g.endPair (c.1, c.2, c.2)) (fun c _ => by simp), Finset.card_univ,
    Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
  ring

/-- The boundary faces of a set of whole tetrahedra have even incidence at
every edge. -/
theorem even_sum_faceIncidence (D : Finset (Fin n)) {C : g.EndPair} (hC : g.tail C ≠ C) :
    Even (∑ f ∈ Finset.univ.filter (fun f : Fin n × Fin 4 => f.1 ∈ D ∧ (g.partner f).1 ∉ D),
      faceIncidence g f C) := by
  classical
  have hinner : Even (∑ f ∈ Finset.univ.filter
      (fun f : Fin n × Fin 4 => f.1 ∈ D ∧ (g.partner f).1 ∈ D), faceIncidence g f C) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun f _ => g.partner f) (fun f _ => ?_)
      (fun f _ _ => g.partner_ne f) (fun f hf => ?_) fun f _ => g.partner_partner f
    · rw [faceIncidence_partner]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, g.partner_partner] at hf ⊢
      exact hf.symm
  have hall : Even (∑ f ∈ Finset.univ.filter (fun f : Fin n × Fin 4 => f.1 ∈ D),
      faceIncidence g f C) := by
    rw [show Finset.univ.filter (fun f : Fin n × Fin 4 => f.1 ∈ D) = D ×ˢ Finset.univ by
      ext f; simp, Finset.sum_product]
    refine Finset.even_sum _ fun t _ => ?_
    simp only [faceIncidence, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.even_sum _ fun p _ => ?_
    by_cases hp : g.endPair (t, p.1, p.2) = C
    · have hne : p.1 ≠ p.2 := fun e => hC (by rw [← hp, g.tail_endPair, ← e])
      simp only [hp, and_true, ← Finset.card_filter]
      rw [(by decide : ∀ b c : Fin 4, b ≠ c →
        (Finset.univ.filter fun a => b ≠ a ∧ c ≠ a).card = 2) _ _ hne]
      exact even_two
    · simp [hp]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun f => (g.partner f).1 ∈ D),
    Finset.filter_filter, Finset.filter_filter, Nat.even_add] at hall
  exact hall.1 hinner

/-- The weight of the neighbourhood coordinates: the oriented edges outside the set. -/
theorem coordinateWeight_neighbourhoodCoordinates {K : Set g.EndPair}
    (hE : ∀ t, IsClusterRelation (cornerRelation g K t)) :
    g.coordinateWeight (neighbourhoodCoordinates g K) =
      {C : g.EndPair | g.tail C ≠ C ∧ C ∉ K}.ncard := by
  classical
  have := Fintype.ofFinite g.EndPair
  let _ := Fintype.ofFinite g.EdgeClass
  have hedge : ∀ C : g.EdgeClass,
      edgeCount (neighbourhoodCoordinates g K) (g.exists_edgeClass C).choose =
        if (C.1 : g.EndPair) ∈ K then 0 else 2 := fun C => by
    have hC := congrArg Subtype.val (g.exists_edgeClass C).choose_spec
    revert hC
    generalize (g.exists_edgeClass C).choose = o
    obtain ⟨⟨t, i, j⟩, hij⟩ := o
    intro hC
    change g.endPair (t, i, j) = C.1 at hC
    change arcSum (neighbourhoodCoordinates g K) (t, thirdCorner i j) i +
      arcSum (neighbourhoodCoordinates g K) (t, thirdCorner i j) j = _
    rw [arcSum_neighbourhoodCoordinates hE, arcSum_neighbourhoodCoordinates hE,
      clusterArcs_add (hE t) hij (thirdCorner_ne i j).1 (thirdCorner_ne i j).2, ← hC]
    exact if_congr (cornerRelation_iff.trans (or_iff_right hij)) rfl rfl
  rw [coordinateWeight]
  simp only [hedge, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    smul_eq_mul, Nat.mul_div_cancel _ (show 0 < 2 by norm_num)]
  rw [Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun C _ => C.1) (fun C hC => ?_) (fun C _ D _ e => Subtype.ext e)
    fun C hC => ?_
  · exact Set.mem_toFinset.2 ⟨C.2, (Finset.mem_filter.1 hC).2⟩
  · obtain ⟨h1, h2⟩ := Set.mem_toFinset.1 hC
    exact ⟨⟨C, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩

/-- The defects of the tetrahedra add up. -/
theorem sum_cluster_defect {K : Set g.EndPair}
    (hE : ∀ t, IsClusterRelation (cornerRelation g K t)) :
    4 * n + 2 * (∑ p, neighbourhoodCoordinates g K p) + 4 * (edgeTetrahedra g K).card =
      (∑ t, ∑ a, ∑ b, arcSum (neighbourhoodCoordinates g K) (t, a) b) +
        2 * (edgeFaces g K).card := by
  classical
  have hR : (edgeFaces g K).card = ∑ t, fullFaces (cornerRelation g K t) := by
    rw [edgeFaces, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
  rw [hR, Fintype.sum_prod_type, edgeTetrahedra, Finset.card_filter, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, show 4 * n = ∑ _t : Fin n, 4 by simp [mul_comm],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := cluster_defect (hE t)
  simp only [arcSum_neighbourhoodCoordinates hE, mul_ite, mul_one, mul_zero,
    neighbourhoodCoordinates]
  exact h

/-- With spent faces as counted, the full tetrahedra are at most half the other full faces. -/
theorem two_mul_card_edgeTetrahedra_le [ConnectedSpace g.space] {K : Set g.EndPair}
    {F : Finset (Fin n × Fin 4)} (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hodd : ∀ Φ ⊆ F, (∀ f ∈ Φ, g.partner f ∉ Φ) → Φ.Nonempty →
      ∃ C, g.tail C ≠ C ∧ Odd (∑ f ∈ Φ, faceIncidence g f C))
    (hnot : ∃ t, t ∉ edgeTetrahedra g K) :
    2 * (edgeTetrahedra g K).card ≤ (edgeFaces g K \ F).card := by
  classical
  have hRpartner : ∀ f ∈ edgeFaces g K, g.partner f ∈ edgeFaces g K := fun f hf => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i j hi hj => ?_⟩
    obtain ⟨i, rfl⟩ := (g.vertexMap f).surjective i
    obtain ⟨j, rfl⟩ := (g.vertexMap f).surjective j
    rw [← g.vertexMap_self f, (g.vertexMap f).injective.ne_iff] at hi hj
    have h0 := cornerRelation_iff.1 ((Finset.mem_filter.1 hf).2 i j hi hj)
    refine cornerRelation_iff.2 (h0.imp (congrArg _) fun h0 => ?_)
    rwa [g.endPair_map hi.symm hj.symm]
  set N := edgeFaces g K \ F with hNdef
  let index : Fin n × Fin 4 → Fin (n * 4) := finProdFinEquiv
  let N' := N.filter fun f => index f < index (g.partner f)
  have hNN : 2 * N'.card ≤ N.card := by
    have hd : Disjoint N' (N'.image g.partner) := Finset.disjoint_left.2 fun f hf hf' => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf'
      have h1 := (Finset.mem_filter.1 hf).2
      rw [g.partner_partner] at h1
      exact lt_asymm h1 (Finset.mem_filter.1 he).2
    have hsub : N' ∪ N'.image g.partner ⊆ N := Finset.union_subset (Finset.filter_subset _ _)
      fun f hf => by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
        obtain ⟨heR, heF⟩ := Finset.mem_sdiff.1 (Finset.mem_filter.1 he).1
        exact Finset.mem_sdiff.2
          ⟨hRpartner e heR, fun hm => heF (g.partner_partner e ▸ hF _ hm)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun a b e => by
        simpa [g.partner_partner] using congrArg g.partner e)] at this
    omega
  have hinj : (edgeTetrahedra g K).card ≤ N'.card := by
    refine (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 ?_
    rw [← Finset.card_powerset, ← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn
      (fun S => N'.filter fun f => ¬(f.1 ∈ S ↔ (g.partner f).1 ∈ S))
      (fun S _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) fun S hS S' hS' e => ?_
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hS'
    let D := Finset.univ.filter fun t => ¬(t ∈ S ↔ t ∈ S')
    have hDfull : ∀ t ∈ D, fullFaces (cornerRelation g K t) = 4 := fun t ht => by
      by_cases htS : t ∈ S
      · exact (Finset.mem_filter.1 (hS htS)).2
      · by_cases htS' : t ∈ S'
        · exact (Finset.mem_filter.1 (hS' htS')).2
        · exact absurd (iff_of_false htS htS') (Finset.mem_filter.1 ht).2
    let Φ := Finset.univ.filter fun f : Fin n × Fin 4 => f.1 ∈ D ∧ (g.partner f).1 ∉ D
    have hΦF : Φ ⊆ F := fun f hf => by
      obtain ⟨hf1, hf2⟩ := (Finset.mem_filter.1 hf).2
      by_contra hfF
      have hfR : f ∈ edgeFaces g K := Finset.mem_filter.2
        ⟨Finset.mem_univ f, fun i j _ _ => fullFaces_eq_four_iff.1 (hDfull _ hf1) i j⟩
      have hfN : f ∈ N := Finset.mem_sdiff.2 ⟨hfR, hfF⟩
      have hfN' : g.partner f ∈ N := Finset.mem_sdiff.2
        ⟨hRpartner f hfR, fun hm => hfF (g.partner_partner f ▸ hF _ hm)⟩
      have key : (¬(f.1 ∈ S ↔ (g.partner f).1 ∈ S)) ↔ ¬(f.1 ∈ S' ↔ (g.partner f).1 ∈ S') := by
        rcases lt_or_gt_of_ne (fun h => g.partner_ne f (finProdFinEquiv.injective h).symm :
            index f ≠ index (g.partner f)) with hlt | hlt
        · have hm : f ∈ N' := Finset.mem_filter.2 ⟨hfN, hlt⟩
          simpa [hm] using Finset.ext_iff.1 e f
        · have hm : g.partner f ∈ N' := Finset.mem_filter.2
            ⟨hfN', by rwa [g.partner_partner]⟩
          have := Finset.ext_iff.1 e (g.partner f)
          simp only [Finset.mem_filter, hm, true_and, g.partner_partner] at this
          exact not_congr (iff_comm.trans ((not_iff_not.1 this).trans iff_comm))
      have h1 := (Finset.mem_filter.1 hf1).2
      have h2 : (g.partner f).1 ∈ S ↔ (g.partner f).1 ∈ S' := by
        by_contra hne
        exact hf2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      exact h1 (by
        by_cases hB : (g.partner f).1 ∈ S
        · have hB' := h2.1 hB
          simp only [hB, hB', iff_true, not_iff_not] at key
          exact key
        · have hB' := (not_congr h2).1 hB
          simp only [hB, hB', iff_false, not_not] at key
          exact key)
    have hΦ0 : Φ = ∅ := by
      by_contra hne
      obtain ⟨C, hC, hCodd⟩ := hodd Φ hΦF (fun f hf hf' => by
        have := (Finset.mem_filter.1 hf').2
        exact this.2 (by rw [g.partner_partner]; exact (Finset.mem_filter.1 hf).2.1))
        (Finset.nonempty_iff_ne_empty.2 hne)
      exact Nat.not_even_iff_odd.2 hCodd (even_sum_faceIncidence D hC)
    by_contra hne
    obtain ⟨t₁, ht₁⟩ : ∃ t, t ∈ D := by
      by_contra hall
      push Not at hall
      exact hne (Finset.ext fun t => by
        by_contra hx
        exact hall t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hx⟩))
    have hDall : ∀ t, t ∈ D := forall_of_connectedSpace (g := g) ht₁ fun t a ht => by
      by_contra hn
      exact Finset.notMem_empty (t, a)
        (hΦ0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ (t, a), ht, hn⟩)
    obtain ⟨t, ht⟩ := hnot
    exact ht (Finset.mem_filter.2 ⟨Finset.mem_univ t, hDfull t (hDall t)⟩)
  omega

/-- A vertex connected with another one has a corner without triangle. -/
theorem exists_corner_eq_zero {K : Set g.EndPair} (hK : GrownEdges g K)
    (hE : ∀ t, IsClusterRelation (cornerRelation g K t))
    (hv : ∃ c d : Fin n × Fin 4, g.endPair (c.1, c.2, c.2) ≠ g.endPair (d.1, d.2, d.2))
    (hcon : ∀ u w, g.tail u = u → g.tail w = w → EdgesConnect g K u w) (c : Fin n × Fin 4) :
    ∃ d : Fin n × Fin 4, g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
      neighbourhoodCoordinates g K (d.1, d.2.castLE (by norm_num)) = 0 := by
  obtain ⟨d, hdc, j, hjd, hdj⟩ : ∃ d : Fin n × Fin 4,
      g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
        ∃ j, j ≠ d.2 ∧ g.endPair (d.1, d.2, j) ∈ K := by
    obtain ⟨u, hu⟩ : ∃ u : g.EndPair,
        u ≠ g.endPair (c.1, c.2, c.2) ∧ g.tail u = u := by
      obtain ⟨p, q, hpq⟩ := hv
      by_cases e : g.endPair (p.1, p.2, p.2) = g.endPair (c.1, c.2, c.2)
      · exact ⟨_, fun e' => hpq (e.trans e'.symm), rfl⟩
      · exact ⟨_, e, rfl⟩
    have hcu := hcon _ u (show g.tail (g.endPair (c.1, c.2, c.2)) = _ from rfl) hu.2
    have key : ∀ {p q : g.EndPair}, EdgesConnect g K p q → p ≠ q →
        (∃ C ∈ K, g.tail C = p) ∧ ∃ C ∈ K, g.tail C = q := by
      intro p q hpq
      induction hpq with
      | rel p q hpq =>
        obtain ⟨C, hC, rfl, rfl⟩ := hpq
        exact fun _ => ⟨⟨C, hC, rfl⟩, _, hK.reverse_mem hC, rfl⟩
      | refl p => exact fun e => (e rfl).elim
      | symm p q _ ih => exact fun e => (ih e.symm).symm
      | trans p r q _ _ ih1 ih2 =>
        intro e
        by_cases h1 : p = r
        · subst h1; exact ih2 e
        by_cases h2 : r = q
        · subst h2; exact ih1 e
        exact ⟨(ih1 h1).1, (ih2 h2).2⟩
    obtain ⟨C, hC, hCc⟩ := (key hcu hu.1.symm).1
    obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair C
    refine ⟨(t, i), hCc, j, fun e => ?_, hC⟩
    exact hK.tail_ne hC (by rw [g.tail_endPair, e])
  exact ⟨d, hdc, clusterVector_corner (hE d.1) hjd.symm (cornerRelation_iff.2 (Or.inr hdj))⟩

/-- **A connected gluing with several vertices that does not close carries normal coordinates of
Euler characteristic at least two that contain no vertex link.**  From a given grown set `P` on,
they have no square in a tetrahedron with two edges of `P` at one corner. -/
theorem exists_eulerCharacteristic_pos_of_not_closes [ConnectedSpace g.space]
    (hrev : g.HasNoReversedEdge) (hsph : ∀ v, g.tail v = v → g.IsSphericalVertex v)
    (hv : ∃ c d : Fin n × Fin 4, g.endPair (c.1, c.2, c.2) ≠ g.endPair (d.1, d.2, d.2))
    {P : Set g.EndPair} (hP : GrownEdges g P) (h : ¬Closes g) :
    ∃ (x : Fin n × Fin 10 → ℕ) (χ : ℤ), SolvesAll g.matchingEquations x ∧ IsCompatible x ∧
      octagonCount x = 0 ∧ g.HasEulerCharacteristic x χ ∧ 2 ≤ χ ∧
        (∀ c : Fin n × Fin 4, ∃ d : Fin n × Fin 4,
          g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
            x (d.1, d.2.castLE (by norm_num)) = 0) ∧
        ∀ t a b c, a ≠ b → a ≠ c → b ≠ c → g.endPair (t, a, b) ∈ P → g.endPair (t, a, c) ∈ P →
          ∀ k : Fin 10, 4 ≤ k.val → x (t, k) = 0 := by
  classical
  obtain ⟨K, hK, hPK, htree, hface⟩ := exists_maximal_grownEdges hP
  obtain ⟨m, F, root, hF, hFK, hcard, hroot, hconn, hcount, hodd⟩ := hK.exists_count hrev
  set x := neighbourhoodCoordinates g K with hxdef
  have hE := isClusterRelation_cornerRelation hK hface
  have hmatch : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b) := fun f b => by
    obtain ⟨t, a⟩ := f
    rw [arcSum_neighbourhoodCoordinates hE, show g.partner (t, a) =
      ((g.partner (t, a)).1, g.vertexMap (t, a) a) from Prod.ext rfl (g.vertexMap_self (t, a)).symm,
      arcSum_neighbourhoodCoordinates hE]
    refine (clusterArcs_map _ (fun i j hi hj => ?_) b).symm
    rw [Bool.eq_iff_iff, cornerRelation_iff, cornerRelation_iff,
      (g.vertexMap (t, a)).injective.eq_iff, g.endPair_map hi.symm hj.symm]
  -- all vertices have one root
  have hadj : ∀ t i j, root (g.endPair (t, i, i)) = root (g.endPair (t, j, j)) := fun t i j => by
    by_cases hij : i = j
    · rw [hij]
    · exact (hconn _ _ rfl rfl).1 (htree t i j hij)
  obtain ⟨⟨t₀, i₀⟩, -, -⟩ := id hv
  have hone : ∀ t i, root (g.endPair (t, i, i)) = root (g.endPair (t₀, i₀, i₀)) := by
    refine fun t => forall_of_connectedSpace (g := g) (t₀ := t₀)
      (P := fun t => ∀ i, root (g.endPair (t, i, i)) = root (g.endPair (t₀, i₀, i₀)))
      (fun i => hadj t₀ i i₀) (fun s a hs i => ?_) t
    obtain ⟨b, hb⟩ := exists_ne a
    rw [hadj _ i (g.vertexMap (s, a) b), g.endPair_map hb.symm hb.symm]
    exact hs b
  have hroots : {v : g.EndPair | g.tail v = v ∧ root v = v}.ncard = 1 := by
    refine Set.ncard_eq_one.2 ⟨root (g.endPair (t₀, i₀, i₀)), Set.ext fun v => ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hv, hvv⟩ => ?_, ?_⟩
    · obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair v
      rw [g.tail_endPair] at hv
      rw [← hvv, ← hv, hone t i]
    · rintro rfl
      exact hroot _ rfl
  have hout : {C : g.EndPair | g.tail C ≠ C ∧ C ∉ K}.ncard + K.ncard =
      {C : g.EndPair | g.tail C ≠ C}.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (s := K) (fun C hC => hK.tail_ne hC) (Set.toFinite _)
  have hcountE := two_mul_ncard_edges hsph
  have hFR : F ⊆ edgeFaces g K := fun f hf => Finset.mem_filter.2
    ⟨Finset.mem_univ f, fun i j hi hj => cornerRelation_iff.2 <| by
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr (hFK f hf i j hi hj hij)⟩
  have hnot : ∃ t, t ∉ edgeTetrahedra g K := by
    by_contra hall
    push Not at hall
    exact h ⟨K, hK, fun t i j hij => (cornerRelation_iff.1 (fullFaces_eq_four_iff.1
      (Finset.mem_filter.1 (hall t)).2 i j)).resolve_left hij⟩
  have hle := two_mul_card_edgeTetrahedra_le hF hodd hnot
  have hN := Finset.card_sdiff_add_card_eq_card hFR
  refine ⟨x, 2 + (edgeFaces g K \ F).card - 2 * (edgeTetrahedra g K).card,
    (g.solvesAll_matchingEquations_iff x).2 hmatch,
    fun t k l hk hl hne => clusterVector_compatible (hE t) hk hl hne, ?_, ?_, by omega,
    exists_corner_eq_zero hK hE hv fun u w hu hw => (hconn u w hu hw).2 ?_,
    fun t a b c hab hac hbc hb hc k hk => clusterVector_square (hE t) hab hac hbc
      (cornerRelation_iff.2 (Or.inr (hPK hb))) (cornerRelation_iff.2 (Or.inr (hPK hc))) hk⟩
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp [hxdef, neighbourhoodCoordinates, clusterVector]
  · rw [HasEulerCharacteristic, eulerTwice, coordinateWeight_neighbourhoodCoordinates hE]
    have hd := congrArg ((↑) : ℕ → ℤ) (sum_cluster_defect hE)
    push_cast at hd
    simp only [← hxdef] at hd ⊢
    omega
  · obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair u
    obtain ⟨⟨t', i', j'⟩, rfl⟩ := g.exists_endPair w
    rw [g.tail_endPair] at hu hw
    rw [← hu, ← hw]
    exact (hone t i).trans (hone t' i').symm

end NormalSurfaces
