/-
The capped complex is a pseudomanifold with cones over closed surfaces at the apexes.
-/
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.Cap

/-!
# The stars in the capped complex

Two tetrahedra meet at every triangle of the capped complex of a piecewise linear 3-manifold and
the tetrahedra at a vertex or round an edge are joined, so the stars of the apexes are cones over
closed connected surfaces.

## Main results

* `NormalSurfaces.Haken.Capping.isTetrahedralPseudomanifold_capComplex`,
  `NormalSurfaces.Haken.Capping.hasConeStars_capComplex`.
-/

open Set Geometry Canon Canon.TriangleSurface

namespace NormalSurfaces.Haken.Capping

noncomputable section

open scoped Classical

variable {N : ℕ} [NeZero N] {F : Set (Finset (Fin N))}

section Manifold

variable (hX : IsPLManifoldSet 3 (spanComplex F).space)
include hX

omit [NeZero N] in
/-- The boundary triangles form a closed surface. -/
theorem isSurface_sides : IsSurface (sides F) ∧ TriangleSurface.boundary (sides F) = ∅ :=
  isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces finite_faces_spanComplex hX)
    (hasVertexLinks_topFaces finite_faces_spanComplex hX)

omit [NeZero N] in
/-- Two boundary triangles meet at an edge of one of them. -/
theorem degree_sides_eq_two {e t : Finset (Fin N → ℝ)} (ht : t ∈ sides F) (het : e ⊆ t)
    (he : e.card = 2) : degree (sides F) e = 2 := by
  obtain ⟨hS, hB⟩ := isSurface_sides hX
  have hmem : e ∈ edges (sides F) := mem_edges.2 ⟨he, t, ht, het⟩
  have h1 : degree (sides F) e ≠ 1 := fun h =>
    Finset.notMem_empty e (hB ▸ Finset.mem_filter.2 ⟨hmem, h⟩)
  have h0 : 0 < degree (sides F) e :=
    Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, het⟩⟩
  have h2 := hS.degree_le e hmem
  omega

/-- Two tetrahedra meet at each triangle. -/
theorem exists_pair {r : Finset (Fin (N + N) → ℝ)} (hr : r ∈ (capComplex F).faces)
    (h3 : r.card = 3) :
    ((topFaces (finite_faces_capComplex F) 3).filter (r ⊆ ·)).card = 2 := by
  set Q := topFaces (finite_faces_spanComplex (F := F)) 3
  obtain ⟨-, T₀, hT₀, hrT₀⟩ := mem_faces_capComplex.1 hr
  by_cases h : ∃ α ∈ r, height N α = 1
  · obtain ⟨α, hα, h1⟩ := h
    obtain ⟨t₀, ht₀, rfl, hα₀⟩ := exists_side_of_height hT₀ (hrT₀ hα) h1
    set e := (r.erase α).image (lowPart N)
    have hlow : ∀ x ∈ r.erase α, height N x ≠ 1 := fun x hx hx1 => by
      obtain ⟨hne, hxr⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_union.1 (hrT₀ hxr) with h | h
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
        simp [height_lowMap] at hx1
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
        exact hne (hα₀ w hw)
    have hre : e.image (lowMap N) = r.erase α :=
      image_lowPart_eq (Or.inr ⟨t₀, ht₀, rfl⟩) ((Finset.erase_subset _ _).trans hrT₀) hlow
    have hec : e.card = 2 := by
      rw [← Finset.card_image_of_injective e lowMap_injective, hre, Finset.card_erase_of_mem hα, h3]
    have het₀ : e ⊆ t₀ := subset_of_image_subset_cap (hre.symm ▸
      (Finset.erase_subset _ _).trans hrT₀)
    have hfilter : (topFaces (finite_faces_capComplex F) 3).filter (r ⊆ ·) =
        ((sides F).filter (e ⊆ ·)).image fun t => t.image (lowMap N) ∪ t.image (apex F) := by
      ext T
      simp only [Finset.mem_filter, mem_topFaces_capComplex, Finset.mem_image]
      constructor
      · rintro ⟨hT, hrT⟩
        obtain ⟨t, ht, rfl, -⟩ := exists_side_of_height hT (hrT hα) h1
        exact ⟨t, ⟨ht, subset_of_image_subset_cap (hre.symm ▸
          (Finset.erase_subset _ _).trans hrT)⟩, rfl⟩
      · rintro ⟨t, ⟨ht, het⟩, rfl⟩
        refine ⟨Or.inr ⟨t, ht, rfl⟩, fun x hx => ?_⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
        rcases eq_or_ne x α with rfl | hne
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, het hv, hα₀ v (het₀ hv)⟩)
        · have : x ∈ e.image (lowMap N) := hre.symm ▸ Finset.mem_erase.2 ⟨hne, hx⟩
          exact Finset.mem_union_left _ (Finset.image_subset_image het this)
    rw [hfilter, Finset.card_image_of_injOn, ← degree, degree_sides_eq_two hX ht₀ het₀ hec]
    intro t _ t' _ he
    exact subset_antisymm
      (subset_of_image_subset_cap (F := F) (Finset.subset_union_left.trans he.subset))
      (subset_of_image_subset_cap (F := F) (Finset.subset_union_left.trans he.symm.subset))
  · push Not at h
    set u := r.image (lowPart N)
    have hu : u.image (lowMap N) = r := image_lowPart_eq hT₀ hrT₀ h
    have hu3 : u.card = 3 := by
      rw [← Finset.card_image_of_injective u lowMap_injective, hu, h3]
    obtain ⟨q₀, hq₀, huq₀⟩ : ∃ q ∈ Q, u ⊆ q := by
      rcases hT₀ with ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨q, hq, Finset.image_subset_image_iff lowMap_injective |>.1 (hu.symm ▸ hrT₀)⟩
      · obtain ⟨q, hq, htq⟩ := exists_tet_of_mem_sides ht
        exact ⟨q, hq, (subset_of_image_subset_cap (hu.symm ▸ hrT₀)).trans htq⟩
    have hdeg0 : 0 < degree Q u := Finset.card_pos.2 ⟨q₀, Finset.mem_filter.2 ⟨hq₀, huq₀⟩⟩
    have hdeg2 : degree Q u ≤ 2 :=
      (isThreeManifoldComplex_topFaces finite_faces_spanComplex hX).degree_le u hu3
    have hfilter : (topFaces (finite_faces_capComplex F) 3).filter (r ⊆ ·) =
        (Q.filter (u ⊆ ·)).image (·.image (lowMap N)) ∪
          ((sides F).filter (· = u)).image fun t => t.image (lowMap N) ∪ t.image (apex F) := by
      ext T
      simp only [Finset.mem_filter, mem_topFaces_capComplex, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩, hrT⟩
        · exact .inl ⟨q, ⟨hq, Finset.image_subset_image_iff lowMap_injective |>.1
            (hu.symm ▸ hrT)⟩, rfl⟩
        · exact .inr ⟨t, ⟨ht, (Finset.eq_of_subset_of_card_le
            (subset_of_image_subset_cap (hu.symm ▸ hrT))
              (by rw [hu3, (mem_boundaryTriangles.1 ht).1])).symm⟩, rfl⟩
      · rintro (⟨q, ⟨hq, huq⟩, rfl⟩ | ⟨t, ⟨ht, rfl⟩, rfl⟩)
        · exact ⟨Or.inl ⟨q, hq, rfl⟩, hu ▸ Finset.image_subset_image huq⟩
        · exact ⟨Or.inr ⟨_, ht, rfl⟩, hu ▸ Finset.subset_union_left⟩
    rw [hfilter, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
      (Finset.image_injective lowMap_injective), ← degree]
    · by_cases hus : u ∈ sides F
      · rw [(mem_boundaryTriangles.1 hus).2, show (sides F).filter (· = u) = {u} from
          Finset.ext fun t => by simp only [Finset.mem_filter, Finset.mem_singleton]
                                 exact ⟨And.right, fun e => ⟨e ▸ hus, e⟩⟩,
          Finset.image_singleton, Finset.card_singleton]
      · have h1 : degree Q u ≠ 1 := fun e => hus (mem_boundaryTriangles.2 ⟨hu3, e⟩)
        rw [Finset.filter_eq_empty_iff.2 fun t ht (e : t = u) => hus (e ▸ ht), Finset.image_empty,
          Finset.card_empty]
        omega
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
      rintro _ ⟨q, -, rfl⟩ t ⟨ht, rfl⟩ he
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < r.card by omega)
      obtain ⟨w, hw, -⟩ := Finset.mem_image.1 (hu.symm ▸ hv)
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1
        (he ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem (apex F) hw))
      simpa [height_apex, height_lowMap] using congrArg (height N) hy

omit hX in
/-- Two tetrahedra with three common vertices are one or adjacent. -/
theorem adjAround_of_subset {s a b u : Finset (Fin (N + N) → ℝ)} (ha : IsCapTet F a)
    (hb : IsCapTet F b) (hsa : s ⊆ a) (hsb : s ⊆ b) (hu : u.card = 3) (hua : u ⊆ a)
    (hub : u ⊆ b) : Relation.ReflTransGen (AdjAround (capComplex F) 3 s) a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact .refl
  have hmem : ∀ {T}, IsCapTet F T → T ∈ (capComplex F).faces := fun hT =>
    ((mem_topFaces _).1 (mem_topFaces_capComplex.2 hT)).1
  have hle : 3 ≤ (a ∩ b).card := hu ▸ Finset.card_le_card (Finset.subset_inter hua hub)
  have hlt : (a ∩ b).card < 4 := by
    by_contra! h
    exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (ha.card_eq.trans_le h)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hb.card_eq.trans_le h)))
  exact .single ⟨⟨hmem ha, hsa, ha.card_eq⟩, ⟨hmem hb, hsb, hb.card_eq⟩, by omega⟩

/-- The tetrahedra at one or two low vertices are joined. -/
theorem joined_low {c : Finset (Fin N → ℝ)} (hne : c.Nonempty) (hc : c.card ≤ 2)
    {a b : Finset (Fin (N + N) → ℝ)} (ha : IsCapTet F a) (hca : c.image (lowMap N) ⊆ a)
    (hb : IsCapTet F b) (hcb : c.image (lowMap N) ⊆ b) :
    Relation.ReflTransGen (AdjAround (capComplex F) 3 (c.image (lowMap N))) a b := by
  set Q := topFaces (finite_faces_spanComplex (F := F)) 3
  have hstep : ∀ a, IsCapTet F a → c.image (lowMap N) ⊆ a → ∃ q ∈ Q, c ⊆ q ∧
      Relation.ReflTransGen (AdjAround (capComplex F) 3 (c.image (lowMap N))) a
        (q.image (lowMap N)) ∧
      Relation.ReflTransGen (AdjAround (capComplex F) 3 (c.image (lowMap N)))
        (q.image (lowMap N)) a := by
    rintro a (⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩) hca
    · exact ⟨q, hq, Finset.image_subset_image_iff lowMap_injective |>.1 hca, .refl, .refl⟩
    · obtain ⟨q, hq, htq⟩ := exists_tet_of_mem_sides ht
      have hct := subset_of_image_subset_cap hca
      have h3 : (t.image (lowMap N)).card = 3 := by
        rw [Finset.card_image_of_injective _ lowMap_injective, (mem_boundaryTriangles.1 ht).1]
      have hq' : IsCapTet F (q.image (lowMap N)) := Or.inl ⟨q, hq, rfl⟩
      exact ⟨q, hq, hct.trans htq,
        adjAround_of_subset (Or.inr ⟨t, ht, rfl⟩) hq' hca
          (Finset.image_subset_image (hct.trans htq)) h3 Finset.subset_union_left
          (Finset.image_subset_image htq),
        adjAround_of_subset hq' (Or.inr ⟨t, ht, rfl⟩)
          (Finset.image_subset_image (hct.trans htq)) hca h3 (Finset.image_subset_image htq)
          Finset.subset_union_left⟩
  obtain ⟨q, hq, hcq, haq, -⟩ := hstep a ha hca
  obtain ⟨q', hq', hcq', -, hbq⟩ := hstep b hb hcb
  refine (haq.trans ?_).trans hbq
  have hchain := (isThreeManifoldComplex_topFaces finite_faces_spanComplex hX).star_connected
    c hne hc q hq hcq q' hq' hcq'
  clear haq hbq hq' hcq' hca hcb
  induction hchain with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨hx, hy, u, hu, hcu, hux, huy⟩ := hadj
    refine ih.trans (adjAround_of_subset (Or.inl ⟨_, hx, rfl⟩) (Or.inl ⟨_, hy, rfl⟩)
      (Finset.image_subset_image (hcu.trans hux)) (Finset.image_subset_image (hcu.trans huy))
      (u := u.image (lowMap N)) ?_ (Finset.image_subset_image hux) (Finset.image_subset_image huy))
    rw [Finset.card_image_of_injective _ lowMap_injective, hu]

/-- The cones at a boundary vertex are joined round the edge to its apex. -/
theorem joined_apex_edge {v : Fin N → ℝ} {t t' : Finset (Fin N → ℝ)} (ht : t ∈ sides F)
    (hvt : v ∈ t) (ht' : t' ∈ sides F) (hvt' : v ∈ t') :
    Relation.ReflTransGen (AdjAround (capComplex F) 3 {apex F v, lowMap N v})
      (t.image (lowMap N) ∪ t.image (apex F)) (t'.image (lowMap N) ∪ t'.image (apex F)) := by
  have hchain := (isSurface_sides hX).1.star_connected v t ht hvt t' ht' hvt'
  clear ht' hvt'
  induction hchain with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨hx, hy, e, he, hve, hex, hey⟩ := hadj
    have hsub : ∀ {z}, z ∈ sides F → e ⊆ z →
        insert (apex F v) (e.image (lowMap N)) ⊆ z.image (lowMap N) ∪ z.image (apex F) :=
      fun hz hez => Finset.insert_subset (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨v, hez hve, rfl⟩))
        ((Finset.image_subset_image hez).trans Finset.subset_union_left)
    have hpair : ({apex F v, lowMap N v} : Finset (Fin (N + N) → ℝ)) ⊆
        insert (apex F v) (e.image (lowMap N)) :=
      Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hve))
    refine ih.trans (adjAround_of_subset (Or.inr ⟨_, hx, rfl⟩) (Or.inr ⟨_, hy, rfl⟩)
      (hpair.trans (hsub hx hex)) (hpair.trans (hsub hy hey))
      (u := insert (apex F v) (e.image (lowMap N))) ?_ (hsub hx hex) (hsub hy hey))
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ lowMap_injective,
      (mem_edges.1 he).1]
    simp only [Finset.mem_image, not_exists, not_and]
    intro w _ h
    simpa [height_apex, height_lowMap] using congrArg (height N) h

/-- The cones over one apex are joined at it. -/
theorem joined_apex {v w : Fin N → ℝ} {t t' : Finset (Fin N → ℝ)} (ht : t ∈ sides F)
    (hvt : v ∈ t) (ht' : t' ∈ sides F) (hwt' : w ∈ t') (he : apex F v = apex F w) :
    Relation.ReflTransGen (AdjAround (capComplex F) 3 {apex F v})
      (t.image (lowMap N) ∪ t.image (apex F)) (t'.image (lowMap N) ∪ t'.image (apex F)) := by
  have hedge : ∀ u, apex F u = apex F v → ∀ s ∈ sides F, u ∈ s → ∀ s' ∈ sides F, u ∈ s' →
      Relation.ReflTransGen (AdjAround (capComplex F) 3 {apex F v})
        (s.image (lowMap N) ∪ s.image (apex F)) (s'.image (lowMap N) ∪ s'.image (apex F)) :=
    fun u hu s hs hus s' hs' hus' => Relation.ReflTransGen.mono (fun p q hpq => by
      obtain ⟨⟨hp, hsp, hpc⟩, ⟨hq, hsq, hqc⟩, hc⟩ := hpq
      exact ⟨⟨hp, Finset.singleton_subset_iff.2 (hu ▸ hsp (Finset.mem_insert_self _ _)), hpc⟩,
        ⟨hq, Finset.singleton_subset_iff.2 (hu ▸ hsq (Finset.mem_insert_self _ _)), hqc⟩, hc⟩) _ _
      (joined_apex_edge hX hs hus hs' hus')
  have hclass : (sideRel F).r v w := by
    have hunit : ∀ {z s}, s ∈ sides F → z ∈ s → ∃ a, z = unitVertex a := fun hs hz => by
      obtain ⟨q, hq, hsq⟩ := exists_tet_of_mem_sides hs
      exact exists_eq_unitVertex ((mem_topFaces _).1 hq).1 (hsq hz)
    obtain ⟨a, rfl⟩ := hunit ht hvt
    obtain ⟨b, rfl⟩ := hunit ht' hwt'
    have hl : capLabel F (unitVertex a) = capLabel F (unitVertex b) :=
      (Fin.natAdd_inj N).1 (unitVertex.injective he)
    let f : Fin N → Quotient (sideRel F) := fun x => Quotient.mk (sideRel F) (unitVertex x)
    have hf : ∀ x, f (capLabel F (unitVertex x)) = f x := fun x =>
      Function.invFun_eq (f := f) ⟨x, rfl⟩
    exact Quotient.exact ((hf a).symm.trans ((congrArg f hl).trans (hf b)))
  let J : (Fin N → ℝ) → (Fin N → ℝ) → Prop := fun x y => x = y ∨
    ((∃ s ∈ sides F, x ∈ s) ∧ (∃ s ∈ sides F, y ∈ s) ∧ apex F x = apex F y ∧
      (apex F x = apex F v → ∀ s ∈ sides F, x ∈ s → ∀ s' ∈ sides F, y ∈ s' →
        Relation.ReflTransGen (AdjAround (capComplex F) 3 {apex F v})
          (s.image (lowMap N) ∪ s.image (apex F)) (s'.image (lowMap N) ∪ s'.image (apex F))))
  have hJ : ∀ x y, (sideRel F).r x y → J x y ∧ J y x := by
    intro x y h
    induction h with
    | rel x y hxy =>
      obtain ⟨s, hs, hxs, hys⟩ := hxy
      have := apex_eq hs hxs hys
      exact ⟨.inr ⟨⟨s, hs, hxs⟩, ⟨s, hs, hys⟩, this, fun hx p hp hxp p' hp' hyp' =>
          (hedge x hx p hp hxp s hs hxs).trans (hedge y (this ▸ hx) s hs hys p' hp' hyp')⟩,
        .inr ⟨⟨s, hs, hys⟩, ⟨s, hs, hxs⟩, this.symm, fun hy p hp hyp p' hp' hxp' =>
          (hedge y hy p hp hyp s hs hys).trans (hedge x (this ▸ hy) s hs hxs p' hp' hxp')⟩⟩
    | refl x => exact ⟨.inl rfl, .inl rfl⟩
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' =>
      have key : ∀ {x y z}, J x y → J y z → J x z := by
        intro x y z h h'
        rcases h with rfl | ⟨hx, ⟨s, hs, hys⟩, hxy, hchain⟩
        · exact h'
        rcases h' with rfl | ⟨-, hz, hyz, hchain'⟩
        · exact .inr ⟨hx, ⟨s, hs, hys⟩, hxy, hchain⟩
        · exact .inr ⟨hx, hz, hxy.trans hyz, fun h p hp hxp p' hp' hzp' =>
            (hchain h p hp hxp s hs hys).trans (hchain' (hxy ▸ h) s hs hys p' hp' hzp')⟩
      exact ⟨key ih.1 ih'.1, key ih'.2 ih.2⟩
  rcases (hJ v w hclass).1 with rfl | ⟨-, -, -, h⟩
  · exact hedge v rfl t ht hvt t' ht' hwt'
  · exact h rfl t ht hvt t' ht' hwt'

/-- **Two tetrahedra at each triangle of the capped complex, the links joined.** -/
theorem isTetrahedralPseudomanifold_capComplex :
    GluingSpines.IsTetrahedralPseudomanifold (capComplex F) := by
  refine ⟨finite_faces_capComplex F, fun s hs => ?_, fun r hr h3 => exists_pair hX hr h3,
    fun v w hvw a ha hva b hb hvb => ?_, fun v a ha hva b hb hvb => ?_⟩
  · obtain ⟨-, T, hT, hsT⟩ := mem_faces_capComplex.1 hs
    exact ⟨T, mem_topFaces_capComplex.2 hT, hsT⟩
  · rw [mem_topFaces_capComplex] at ha hb
    have hcase : ∀ {p q}, p ≠ q → height N p = 1 → {p, q} ⊆ a → {p, q} ⊆ b →
        Relation.ReflTransGen (AdjAround (capComplex F) 3 {p, q}) a b := by
      intro p q hpq hp hpa hpb
      obtain ⟨t, ht, rfl, hpt⟩ := exists_side_of_height ha (hpa (Finset.mem_insert_self _ _)) hp
      obtain ⟨t', ht', rfl, hpt'⟩ := exists_side_of_height hb (hpb (Finset.mem_insert_self _ _)) hp
      obtain ⟨z, hz⟩ := Finset.card_pos.1
        (show 0 < t.card by rw [(mem_boundaryTriangles.1 ht).1]; norm_num)
      rcases (mem_cap_iff ht hz).1 (hpa (show q ∈ ({p, q} : Finset _) by simp)) with
        ⟨u, hu, rfl⟩ | rfl
      · have hut' : u ∈ t' := subset_of_image_subset_cap (F := F) (t := t') (c := {u})
          (by simpa using hpb (show lowMap N u ∈ {p, lowMap N u} by simp))
          (Finset.mem_singleton_self u)
        rw [← hpt u hu]
        exact joined_apex_edge hX ht hu ht' hut'
      · exact absurd (hpt z hz).symm hpq
    rcases eq_or_ne (height N v) 1 with h | h
    · exact hcase hvw h hva hvb
    rcases eq_or_ne (height N w) 1 with h' | h'
    · rw [Finset.pair_comm] at hva hvb ⊢
      exact hcase hvw.symm h' hva hvb
    have hlow := image_lowPart_eq ha hva (by simp [h, h'])
    rw [← hlow] at hva hvb ⊢
    refine joined_low hX ?_ ?_ ha hva hb hvb
    · exact (Finset.insert_nonempty v {w}).image _
    · exact Finset.card_image_le.trans Finset.card_le_two
  · rw [mem_topFaces_capComplex] at ha hb
    rcases eq_or_ne (height N v) 1 with h | h
    · obtain ⟨t, ht, rfl, hvt⟩ := exists_side_of_height ha hva h
      obtain ⟨t', ht', rfl, hvt'⟩ := exists_side_of_height hb hvb h
      obtain ⟨x, hx⟩ := Finset.card_pos.1
        (show 0 < t.card by rw [(mem_boundaryTriangles.1 ht).1]; norm_num)
      obtain ⟨y, hy⟩ := Finset.card_pos.1
        (show 0 < t'.card by rw [(mem_boundaryTriangles.1 ht').1]; norm_num)
      rw [← hvt x hx]
      exact joined_apex hX ht hx ht' hy ((hvt x hx).trans (hvt' y hy).symm)
    · have hlow := image_lowPart_eq (s := {v}) ha (Finset.singleton_subset_iff.2 hva)
        (by simpa using h)
      rw [← Finset.singleton_subset_iff, ← hlow] at hva hvb
      rw [← hlow]
      exact joined_low hX ((Finset.singleton_nonempty v).image _)
        (Finset.card_image_le.trans (by simp)) ha hva hb hvb

omit hX in
/-- The members of the apexes are the apexes over boundary vertices. -/
theorem mem_apexes {x : Fin (N + N) → ℝ} :
    x ∈ apexes F ↔ ∃ t ∈ sides F, ∃ v ∈ t, apex F v = x := by
  simp only [apexes, Finset.mem_image, mem_vertices]
  exact ⟨fun ⟨v, ⟨t, ht, hv⟩, e⟩ => ⟨t, ht, v, hv, e⟩, fun ⟨t, ht, v, hv, e⟩ => ⟨v, ⟨t, ht, hv⟩, e⟩⟩

omit hX in
/-- The apexes are vertices. -/
theorem singleton_mem_capComplex {x : Fin (N + N) → ℝ} (hx : x ∈ apexes F) :
    ({x} : Finset (Fin (N + N) → ℝ)) ∈ (capComplex F).faces := by
  obtain ⟨t, ht, v, hv, rfl⟩ := mem_apexes.1 hx
  exact mem_faces_capComplex.2 ⟨Finset.singleton_nonempty _, _, Or.inr ⟨t, ht, rfl⟩,
    Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩

/-- **The stars of the apexes are cones over surfaces and no edge joins two of them.** -/
theorem hasConeStars_capComplex [LinearOrder (Fin (N + N) → ℝ)] :
    Ends.HasConeStars (capComplex F) (apexes F) := by
  refine GluingSpines.IsTetrahedralPseudomanifold.hasConeStars ?_
    (fun x hx => singleton_mem_capComplex hx) fun x hx y hy hxy h => ?_
  · convert isTetrahedralPseudomanifold_capComplex hX
  · obtain ⟨t, ht, v, hv, rfl⟩ := mem_apexes.1 hx
    obtain ⟨s, hs, w, hw, rfl⟩ := mem_apexes.1 hy
    obtain ⟨-, T, hT, hsub⟩ := mem_faces_capComplex.1 h
    obtain ⟨hvT, hwT⟩ : apex F v ∈ T ∧ apex F w ∈ T := by
      constructor <;> apply hsub <;> simp
    obtain ⟨t', -, rfl, h'⟩ := exists_side_of_height hT hvT (height_apex v)
    rcases Finset.mem_union.1 hwT with hm | hm
    · obtain ⟨u, -, e⟩ := Finset.mem_image.1 hm
      simpa [height_apex, height_lowMap] using congrArg (height N) e
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hm
      exact hxy ((h' u hu).symm.trans e)

end Manifold

end

end NormalSurfaces.Haken.Capping
