/-
Necks and marked discs joined through a sphere with two holes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.PlanarGenus

/-!
# Pieces joined through a sphere

Two necks joined by an annulus free of special points form a neck, and a neck and a marked disc
so joined a marked disc; a neck and a disc free of special points form a disc.  The exceptions
would make a component of the stable curve a sphere with at most two special points, so they do
not occur.

## Main results

* `StableMappingClass.Moduli.not_isClopen_union_discs`
* `StableMappingClass.Moduli.isNeck_join`, `StableMappingClass.Moduli.isMarkedDisc_join`,
  `StableMappingClass.Moduli.exists_disc_join`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {D : StableNodalCurve g n}

/-- An embedded disc is compact, connected and has logarithms. -/
theorem isLogTrivial_range_disc {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {a : C(closedBall (0 : ℂ) 1, Y)} (ha : Injective a) :
    IsCompact (range a) ∧ IsPreconnected (range a) ∧ Jordan.IsLogTrivial (range a) := by
  classical
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  refine ⟨isCompact_range a.continuous, isPreconnected_range a.continuous, ?_⟩
  let γ : ℂ → Y := fun v =>
    if h : v ∈ closedBall (0 : ℂ) 1 then a ⟨v, h⟩ else a ⟨0, mem_closedBall_self zero_le_one⟩
  have hγ : ∀ v : closedBall (0 : ℂ) 1, γ v = a v := fun v => dif_pos v.2
  have hr : γ '' closedBall 0 1 = range a := by
    ext y
    exact ⟨fun ⟨v, hv, hy⟩ => ⟨⟨v, hv⟩, (hγ ⟨v, hv⟩).symm.trans hy⟩,
      fun ⟨v, hy⟩ => ⟨v, v.2, (hγ v).trans hy⟩⟩
  rw [← hr]
  refine Jordan.isLogTrivial_image (isCompact_closedBall 0 1) (convex_closedBall 0 1) ?_ ?_
  · exact continuousOn_iff_continuous_domRestrict.2
      (a.continuous.congr fun v => (hγ v).symm)
  · intro v hv w hw h
    exact congrArg Subtype.val (ha ((hγ ⟨v, hv⟩).symm.trans (h.trans (hγ ⟨w, hw⟩))))

/-- **A component of a stable curve is no sphere with two special points**: two discs with common
circle, whose union is open and has at most two special points, are impossible. -/
theorem not_isClopen_union_discs {a b : C(closedBall (0 : ℂ) 1, D.carrier)} (ha : Injective a)
    (hb : Injective b) {A : Set D.carrier} (hA : IsPreconnected A) (hne : A.Nonempty)
    (hab : range a ∩ range b = A) (hopen : IsOpen (range a ∪ range b)) {p q : D.carrier}
    (hsp : (range D.mark ∪ D.branchSet) ∩ (range a ∪ range b) ⊆ {p, q}) : False := by
  classical
  obtain ⟨hca, hpa, hla⟩ := isLogTrivial_range_disc ha
  obtain ⟨hcb, hpb, hlb⟩ := isLogTrivial_range_disc hb
  set K := range a ∪ range b
  obtain ⟨x, hxa, hxb⟩ : (range a ∩ range b).Nonempty := by rwa [hab]
  have hKc : IsCompact K := hca.union hcb
  have hKp : IsPreconnected K := hpa.union x hxa hxb hpb
  have hcc : connectedComponent x = K :=
    (IsClopen.connectedComponent_subset ⟨hKc.isClosed, hopen⟩ (Or.inl hxa)).antisymm
      (hKp.subset_connectedComponent (Or.inl hxa))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hgen : Surface.genus K = 0 := by
    refine genus_eq_zero_of_forall_hasLogOn fun f hf hf0 => ?_
    set f' : D.carrier → ℂ := fun y => if h : y ∈ K then f ⟨y, h⟩ else 1
    have hf' : ContinuousOn f' K := by
      refine continuousOn_iff_continuous_domRestrict.2 (hf.congr fun y => ?_)
      simp [f', Set.domRestrict]
    have hf'0 : ∀ y, f' y ≠ 0 := fun y => by
      simp only [f']
      split_ifs
      exacts [hf0 _, one_ne_zero]
    obtain ⟨Λ, hΛ, hfΛ⟩ : ContinuousLog.HasLogOn f' K :=
      (hla f' (hf'.mono subset_union_left) fun y _ => hf'0 y).union hca.isClosed hcb.isClosed
        (hab.symm ▸ hA) (hlb f' (hf'.mono subset_union_right) fun y _ => hf'0 y)
    refine ⟨fun y => Λ y, (hΛ.comp_continuous continuous_subtype_val fun y => y.2).continuousOn,
      fun y _ => ?_⟩
    rw [← hfΛ y y.2]
    simp [f']
  have h3 := three_le_genus_add_ncard D x
  rw [hcc, hgen] at h3
  have h2 := (Set.ncard_le_ncard hsp (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at h2
  omega

/-- Each end of a cylinder is preconnected and nonempty. -/
private theorem cylinder_end {Y : Type*} [TopologicalSpace Y] (c : C(Circle × I, Y)) (t : I) :
    IsPreconnected (c '' {w | w.2 = t}) ∧ (c '' {w | w.2 = t}).Nonempty := by
  have he : c '' {w | w.2 = t} = range fun u => c (u, t) := by
    ext y
    exact ⟨fun ⟨⟨u, s⟩, hs, hy⟩ => ⟨u, by subst hs; exact hy⟩, fun ⟨u, hy⟩ => ⟨(u, t), rfl, hy⟩⟩
  exact ⟨he ▸ isPreconnected_range (by fun_prop), _, mem_image_of_mem c (x := (1, t)) rfl⟩

/-- A cylinder with a disc at its first end, meeting it there only, is a disc with the same
centre. -/
private theorem disc_extend {A : Set D.carrier} {p : D.carrier} {P : Set D.carrier}
    (hP : IsMarkedDisc D A p P) {c : C(Circle × I, D.carrier)} (hc : Injective c)
    (h0 : c '' {w | w.2 = 0} = A) (hmeet : P ∩ range c ⊆ A) :
    ∃ e : C(closedBall (0 : ℂ) 1, D.carrier), Injective e ∧ range e = P ∪ range c ∧
      e '' {w | ‖(w : ℂ)‖ = 1} = c '' {w | w.2 = 1} := by
  obtain ⟨a, ha, rfl, rfl, -, -⟩ := hP
  obtain ⟨e, he, her, he1, -⟩ := exists_disc_append ha hc h0.symm hmeet
  exact ⟨e, he, her, he1⟩

/-- **A neck, a free annulus and a neck are a neck**, unless they hold a whole sphere with two
special points. -/
theorem isNeck_join {A B A' B' N N' : Set D.carrier} (hN : IsNeck D A B N)
    (hN' : IsNeck D A' B' N') {c : C(Circle × I, D.carrier)} (hc : Injective c)
    (h0 : c '' {w | w.2 = 0} = B) (h1 : c '' {w | w.2 = 1} = A')
    (hfree : Disjoint (range c) (D.branchSet ∪ range D.mark)) (hNc : N ∩ range c ⊆ B)
    (hN'c : N' ∩ range c ⊆ A') (hdisj : Disjoint N N')
    (hopen : ∀ P Q P' Q', P ∪ Q = N → P' ∪ Q' = N' → Disjoint P Q → Disjoint P' Q' →
      A ⊆ P → B ⊆ Q → A' ⊆ P' → B' ⊆ Q' → IsClosed P → IsClosed Q' →
      IsOpen (Q ∪ range c ∪ P')) :
    IsNeck D A B' (N ∪ range c ∪ N') := by
  have hBc : B ⊆ range c := h0 ▸ image_subset_range _ _
  have hA'c : A' ⊆ range c := h1 ▸ image_subset_range _ _
  rcases hN with ⟨a, ha, rfl, ha0, ha1, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩
  · -- the first is an annulus
    obtain ⟨b, hb, hbr, hb0, hb1⟩ := exists_cylinder_reverse ha
    obtain ⟨c', hc', hcr', hc0', hc1'⟩ := exists_cylinder_reverse hc
    have h := hN'.extend hc' (hc0'.trans h1) (hcr'.symm ▸ hN'c) (hcr'.symm ▸ hfree)
    rw [hc1', h0, hcr'] at h
    have h2 := h.extend hb (hb0.trans ha1)
      (by
        rw [hbr, union_inter_distrib_right]
        refine union_subset ?_ (by rwa [inter_comm])
        rw [inter_comm]
        exact (hdisj.inter_eq.subset).trans (empty_subset _))
      (hbr.symm ▸ hd)
    rw [hb1, ha0, hbr] at h2
    rwa [union_comm N' (range c), union_comm (range c ∪ N'), ← union_assoc] at h2
  rcases hN' with ⟨a', ha', rfl, ha0', ha1', hd'⟩ | ⟨p', q', P', Q', hpq', hPQ', rfl, hP', hQ'⟩
  · -- the second is an annulus
    have h := (IsNeck.symm (show IsNeck D A B (P ∪ Q) from
      .inr ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩)).extend hc h0 hNc hfree
    rw [h1] at h
    have h2 := h.extend ha' ha0'
      (by
        rw [union_inter_distrib_right]
        refine union_subset ((hdisj.inter_eq.subset).trans (empty_subset _)) ?_
        rwa [inter_comm])
      hd'
    rw [ha1'] at h2
    exact h2.symm
  -- otherwise `Q`, the annulus and `P'` are a component
  exfalso
  obtain ⟨e, he, her, he1⟩ := disc_extend hQ hc h0
    ((inter_subset_inter_left _ subset_union_right).trans hNc)
  obtain ⟨a', ha', rfl, rfl, rfl, hp'⟩ := hP'
  obtain ⟨a₀, -, hr₀, hA₀, -, -⟩ := hP
  obtain ⟨b₀, -, hrb, hB₀, -, -⟩ := hQ'
  obtain ⟨aq, -, hrq, hBq, -, hqsp⟩ := hQ
  have hint : range e ∩ range a' = c '' {w | w.2 = 1} := by
    rw [her, h1]
    refine Subset.antisymm ?_ fun y hy => ⟨.inr (hA'c hy), image_subset_range _ _ hy⟩
    rintro y ⟨hy | hy, hy'⟩
    · exact absurd (Or.inl hy') (Set.disjoint_left.1 hdisj (Or.inr hy))
    · exact hN'c ⟨Or.inl hy', hy⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine not_isClopen_union_discs he ha' (cylinder_end c 1).1 (cylinder_end c 1).2 hint ?_
    (p := q) (q := a' ⟨0, mem_closedBall_self zero_le_one⟩) ?_
  · rw [her]
    exact hopen P Q (range a') Q' rfl rfl hPQ hPQ' (hA₀ ▸ hr₀ ▸ image_subset_range _ _)
      (hBq ▸ hrq ▸ image_subset_range _ _) (image_subset_range _ _)
      (hB₀ ▸ hrb ▸ image_subset_range _ _) (hr₀ ▸ (isCompact_range a₀.continuous).isClosed)
      (hrb ▸ (isCompact_range b₀.continuous).isClosed)
  · rw [her, union_comm (range D.mark)]
    rintro y ⟨hy, (hy' | hy') | hy'⟩
    · exact Or.inl (hqsp.subset ⟨hy', hy⟩)
    · exact absurd hy (Set.disjoint_left.1 hfree hy')
    · exact Or.inr (hp'.subset ⟨hy', hy⟩)

/-- **A marked disc, a free annulus and a neck are a marked disc**, unless they hold a whole
sphere with two special points. -/
theorem isMarkedDisc_join {A B B' N N' : Set D.carrier} {m : D.carrier} (hN : IsNeck D A B N)
    (hN' : IsMarkedDisc D B' m N') {c : C(Circle × I, D.carrier)} (hc : Injective c)
    (h0 : c '' {w | w.2 = 0} = B') (h1 : c '' {w | w.2 = 1} = B)
    (hfree : Disjoint (range c) (D.branchSet ∪ range D.mark)) (hNc : N ∩ range c ⊆ B)
    (hN'c : N' ∩ range c ⊆ B') (hdisj : Disjoint N N')
    (hopen : ∀ P Q, P ∪ Q = N → Disjoint P Q → A ⊆ P → B ⊆ Q → IsClosed P →
      IsOpen (Q ∪ range c ∪ N')) :
    IsMarkedDisc D A m (N ∪ range c ∪ N') := by
  have h := hN'.extend hc h0 hN'c hfree
  rw [h1] at h
  rcases hN with ⟨a, ha, rfl, ha0, ha1, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩
  · obtain ⟨b, hb, hbr, hb0, hb1⟩ := exists_cylinder_reverse ha
    have h2 := h.extend hb (hb0.trans ha1) (by
      rw [hbr, union_inter_distrib_right]
      refine union_subset ?_ (by rwa [inter_comm])
      rw [inter_comm]
      exact (hdisj.inter_eq.subset).trans (empty_subset _)) (hbr.symm ▸ hd)
    rw [hb1, ha0, hbr] at h2
    rwa [union_comm N' (range c), union_comm (range c ∪ N'), ← union_assoc] at h2
  exfalso
  obtain ⟨e, he, her, he1, hem, hesp⟩ := h
  obtain ⟨aq, haq, rfl, rfl, rfl, hqsp⟩ := hQ
  obtain ⟨a₀, -, hr₀, hA₀, -, -⟩ := hP
  have hint : range aq ∩ range e = c '' {w | w.2 = 1} := by
    rw [her, h1]
    refine Subset.antisymm ?_ fun y hy => ⟨image_subset_range _ _ hy, Or.inr ?_⟩
    · rintro y ⟨hy, hy' | hy'⟩
      · exact absurd hy' (Set.disjoint_left.1 hdisj (Or.inr hy))
      · exact hNc ⟨Or.inr hy, hy'⟩
    · rw [← h1] at hy
      exact image_subset_range _ _ hy
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine not_isClopen_union_discs haq he (cylinder_end c 1).1 (cylinder_end c 1).2 hint ?_
    (p := aq ⟨0, mem_closedBall_self zero_le_one⟩) (q := m) ?_
  · rw [her, union_comm N', ← union_assoc]
    exact hopen P (range aq) rfl hPQ (hA₀ ▸ hr₀ ▸ image_subset_range _ _)
      (image_subset_range _ _) (hr₀ ▸ (isCompact_range a₀.continuous).isClosed)
  · rw [union_comm (range D.mark)]
    rintro y ⟨hy, hy' | hy'⟩
    · exact Or.inl (hqsp.subset ⟨hy', hy⟩)
    · exact Or.inr (hesp.subset ⟨her ▸ hy', hy⟩)

/-- **A neck and a free disc at one end are a free disc.** -/
theorem exists_disc_join {A B N : Set D.carrier} (hN : IsNeck D A B N)
    {b : C(closedBall (0 : ℂ) 1, D.carrier)} (hb : Injective b)
    (hb1 : b '' {w | ‖(w : ℂ)‖ = 1} = B)
    (hfree : Disjoint (range b) (D.branchSet ∪ range D.mark)) (hNb : N ∩ range b ⊆ B)
    (hopen : ∀ P Q, P ∪ Q = N → Disjoint P Q → A ⊆ P → B ⊆ Q → IsClosed P →
      IsOpen (Q ∪ range b)) :
    ∃ e : C(closedBall (0 : ℂ) 1, D.carrier), Injective e ∧ range e = N ∪ range b ∧
      e '' {w | ‖(w : ℂ)‖ = 1} = A ∧ Disjoint (range e) (D.branchSet ∪ range D.mark) := by
  rcases hN with ⟨a, ha, rfl, ha0, ha1, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩
  · obtain ⟨c, hc, hcr, hc0, hc1⟩ := exists_cylinder_reverse ha
    obtain ⟨e, he, her, he1, -⟩ := exists_disc_append hb hc (hb1.trans (hc0.trans ha1).symm)
      (by rw [hcr, inter_comm, hb1]; exact hNb)
    exact ⟨e, he, by rw [her, hcr, union_comm], he1.trans (hc1.trans ha0),
      by rw [her, hcr]; exact hfree.union_left hd⟩
  exfalso
  obtain ⟨aq, haq, rfl, rfl, rfl, hqsp⟩ := hQ
  obtain ⟨a₀, -, hr₀, hA₀, -, -⟩ := hP
  have hint : range aq ∩ range b = aq '' {w | ‖(w : ℂ)‖ = 1} :=
    ((inter_subset_inter_left _ subset_union_right).trans hNb).antisymm fun y hy =>
      ⟨image_subset_range _ _ hy, by rw [← hb1] at hy; exact image_subset_range _ _ hy⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcirc : IsPreconnected (aq '' {w | ‖(w : ℂ)‖ = 1}) ∧
      (aq '' {w | ‖(w : ℂ)‖ = 1}).Nonempty := by
    refine ⟨IsPreconnected.image ?_ _ aq.continuous.continuousOn,
      _, mem_image_of_mem aq (x := ⟨1, by simp⟩) (by simp)⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert (isPreconnected_sphere (by simp : (1 : Cardinal) < Module.rank ℝ ℂ) (0 : ℂ) 1)
      using 1
    ext v
    simp only [mem_image, mem_ofPred, mem_sphere_zero_iff_norm, Subtype.exists]
    exact ⟨fun ⟨w, _, hw, he⟩ => he ▸ hw, fun h => ⟨v, by simp [h.le], h, rfl⟩⟩
  refine not_isClopen_union_discs haq hb hcirc.1 hcirc.2 hint ?_
    (p := aq ⟨0, mem_closedBall_self zero_le_one⟩) (q := aq ⟨0, mem_closedBall_self zero_le_one⟩) ?_
  · exact hopen P (range aq) rfl hPQ (hA₀ ▸ hr₀ ▸ image_subset_range _ _)
      (image_subset_range _ _) (hr₀ ▸ (isCompact_range a₀.continuous).isClosed)
  · rw [union_comm (range D.mark)]
    rintro y ⟨hy, hy' | hy'⟩
    · exact Or.inl (hqsp.subset ⟨hy', hy⟩)
    · exact absurd hy (Set.disjoint_left.1 hfree hy')

end StableMappingClass.Moduli
