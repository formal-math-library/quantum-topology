import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ExteriorData
import Canon.NormalSurfaces.Knottedness.Proofs.StartEssential
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Exactness
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar

/-!
# The tetrahedra of a triangulated exterior of a knot

Ordered tetrahedra listing those of a triangulated exterior of a tube in the sphere have what the
invariants of the first stage ask for: connected stars, links of inner vertices that are spheres,
a connected boundary that every component meets, and exactness.

## Main results

* `Knottedness.isExteriorData_of_isListing`
-/

open Set Topology Canon

namespace NormalSurfaces.Knottedness

open Stage

/-- A labelling of finitely many simplices that agrees at common vertices is constant when their
union is preconnected. -/
theorem iff_of_isPreconnected_closedSimplex {W ι : Type*} [Fintype W] [Finite ι] (S : ι → Finset W)
    {X : Set (W → ℝ)} (hX : IsPreconnected X) (hcov : ∀ x ∈ X, ∃ k, x ∈ closedSimplex (S k))
    (hsub : ∀ k, closedSimplex (S k) ⊆ X) {r : ι → Prop}
    (hr : ∀ k l a, a ∈ S k → a ∈ S l → (r k ↔ r l)) {k l : ι} (hk : (S k).Nonempty)
    (hl : (S l).Nonempty) : r k ↔ r l := by
  classical
  have hne : ∀ k, (S k).Nonempty → (closedSimplex (S k) : Set (W → ℝ)).Nonempty := by
    rintro k ⟨a, ha⟩
    exact ⟨Pi.single a 1, single_mem_stdSimplex ℝ a,
      fun b hb => Pi.single_eq_of_ne (fun e : b = a => hb (e ▸ ha)) _⟩
  suffices h : ∀ {k l}, (S k).Nonempty → (S l).Nonempty → r k → r l from ⟨h hk hl, h hl hk⟩
  intro k l hk hl hrk
  by_contra hrl
  obtain ⟨a, ha⟩ := hne k hk
  obtain ⟨b, hb⟩ := hne l hl
  obtain ⟨x, -, hx, hx'⟩ := (isPreconnected_closed_iff.1 hX)
    (⋃ m ∈ {m | r m}, closedSimplex (S m)) (⋃ m ∈ {m | ¬ r m}, closedSimplex (S m))
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun m _ => isClosed_closedSimplex _)
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun m _ => isClosed_closedSimplex _)
    (fun y hy => by
      obtain ⟨m, hm⟩ := hcov y hy
      by_cases hrm : r m
      · exact Or.inl (Set.mem_biUnion hrm hm)
      · exact Or.inr (Set.mem_biUnion (s := {m | ¬ r m}) hrm hm))
    ⟨a, hsub k ha, Set.mem_biUnion hrk ha⟩
    ⟨b, hsub l hb, Set.mem_biUnion (s := {m | ¬ r m}) hrl hb⟩
  obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨m', hm', hxm'⟩ := Set.mem_iUnion₂.1 hx'
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxm.1.2.trans_ne one_ne_zero)
  exact hm' ((hr m m' c (by_contra fun h => hc (hxm.2 c h))
    (by_contra fun h => hc (hxm'.2 c h))).1 hm)

section Listed

variable {V : Type*} [LinearOrder V] {n : ℕ} {v : Fin n → Fin 4 → V} {K : TetraComplex V}
  (h : IsStageData v) (hv : IsListing v K)

include h hv

/-- Two listed tetrahedra with a common triangle have matched faces there. -/
theorem exists_matched_of_subset {i j : Fin n} (hij : i ≠ j) {F : Finset V} (hF : F.card = 3)
    (hi : F ⊆ Finset.univ.image (v i)) (hj : F ⊆ Finset.univ.image (v j)) :
    ∃ p q, Matched v p q ∧ p.1 = i ∧ q.1 = j ∧ faceSet v p = F := by
  have hmem : ∀ k, F ⊆ Finset.univ.image (v k) → Finset.univ.image (v k) ∈ K.tetsAt F :=
    fun k hk =>
    Finset.mem_filter.2 ⟨hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩
  obtain ⟨p, hp, rfl⟩ := h.exists_faceSet_eq hv (hmem i hi) hF
  obtain ⟨q, hq, hqj⟩ := h.exists_matched hv (hmem j hj)
    fun e => hij (hv.inj (hp.symm.trans e.symm))
  exact ⟨p, q, hq, hv.inj hp, hv.inj hqj, rfl⟩

/-- Exact tetrahedra make every mod-two labelling of edges that adds up round them and is zero on
the boundary a change of labels at the vertices. -/
theorem exists_eq_add_of_isExact (hex : K.IsExact) (m : V → V → ZMod 2)
    (hm : ∀ i a b c, m (v i a) (v i b) + m (v i b) (v i c) = m (v i a) (v i c))
    (hb : ∀ p, partner v p = none → ∀ a ∈ faceSet v p, ∀ b ∈ faceSet v p, m a b = 0) :
    ∃ f : V → ZMod 2, ∀ i a b, m (v i a) (v i b) = f (v i a) + f (v i b) := by
  have h0 : ∀ i a, m (v i a) (v i a) = 0 := fun i a => by simpa using hm i a a a
  have hsymm : ∀ i a b, m (v i a) (v i b) = m (v i b) (v i a) := fun i a b =>
    CharTwo.add_eq_zero.1 ((hm i a b a).trans (h0 i a))
  let n' : Finset V → ZMod 2 := fun e =>
    if he : e.Nonempty then m (e.min' he) (e.max' he) else 0
  have hn : ∀ i a b, v i a ≠ v i b → n' {v i a, v i b} = m (v i a) (v i b) := fun i a b _ => by
    rcases le_total (v i a) (v i b) with hle | hle
    · simp [n', Finset.min'_insert, Finset.max'_insert, hle]
    · simp [n', Finset.min'_insert, Finset.max'_insert, hle, hsymm i a b]
  have hF : ∀ F ∈ K.triangles, ∑ e ∈ F.powersetCard 2, n' e = 0 := by
    intro F hF
    obtain ⟨s, hs, hsub, hF3⟩ := (TetraComplex.mem_triangles _).1 hF
    rw [hv.tets_eq] at hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hF3
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hsub (by simp : x ∈ ({x, y, z} : Finset V)))
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hsub (by simp : y ∈ ({v i a, y, z} : Finset V)))
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1
      (hsub (by simp : z ∈ ({v i a, v i b, z} : Finset V)))
    have h12 : ({v i a, v i b} : Finset V) ≠ {v i b, v i c} := fun e => by
      have := Finset.ext_iff.1 e (v i a)
      simp [hxy, hxz] at this
    have h13 : ({v i a, v i b} : Finset V) ≠ {v i a, v i c} := fun e => by
      have := Finset.ext_iff.1 e (v i b)
      simp [hxy.symm, hyz] at this
    have h23 : ({v i b, v i c} : Finset V) ≠ {v i a, v i c} := fun e => by
      have := Finset.ext_iff.1 e (v i a)
      simp [hxy, hxz] at this
    have hcard := Finset.card_eq_three.2 ⟨_, _, _, h12, h13, h23, rfl⟩
    rw [show ({v i a, v i b, v i c} : Finset V).powersetCard 2 =
        {{v i a, v i b}, {v i b, v i c}, {v i a, v i c}} from
      (Finset.eq_of_subset_of_card_le (by
        simp [Finset.insert_subset_iff, Finset.mem_powersetCard, hxy, hxz, hyz]) (by
        rw [Finset.card_powersetCard, hF3, hcard]
        decide)).symm,
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simpa using h23),
      Finset.sum_singleton, hn i a b hxy, hn i b c hyz, hn i a c hxz, ← add_assoc, hm,
      CharTwo.add_self_eq_zero]
  obtain ⟨f, hf⟩ := hex n' hF fun e he ⟨F, hF, hbd⟩ => by
    obtain ⟨s, hs, hes, he2⟩ := (TetraComplex.mem_edges _).1 he
    rw [hv.tets_eq] at hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hes (Finset.mem_insert_self x {y}))
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1
      (hes (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    obtain ⟨hFK, hsub⟩ := Finset.mem_filter.1 hF
    obtain ⟨t, ht⟩ := TetraComplex.tetsAt_nonempty hFK
    obtain ⟨p, -, rfl⟩ := h.exists_faceSet_eq hv ht (TetraComplex.card_of_mem_triangles hFK)
    rw [hn i a b hxy]
    exact hb p ((h.isBoundaryTriangle_faceSet_iff hv p).1 hbd) _ (hsub (by simp)) _
      (hsub (by simp))
  refine ⟨f, fun i a b => ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · rw [h0, CharTwo.add_self_eq_zero]
  have hne := (h.injective i).ne hab
  rw [← hn i a b hne, hf _ ((TetraComplex.mem_edges _).2
    ⟨_, hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i),
      by simp [Finset.insert_subset_iff],
      Finset.card_pair hne⟩), Finset.sum_pair hne]

end Listed

section Exterior

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M} {n : ℕ}
  {v : Fin n → Fin 4 → Fin T.numVertices} (h : IsStageData v)
  (hv : IsListing v T.tetraComplex) (hM : IsTopologicalManifoldWithBoundary 3 M)

include h hv hM

/-- A labelling that agrees across the faces at a vertex is constant on its tetrahedra. -/
theorem iff_of_forall_matched_vertex (r : Fin n → Prop) (x : Fin T.numVertices)
    (hr : ∀ p q, Matched v p q → x ∈ faceSet v p → (r p.1 ↔ r q.1)) :
    ∀ i a j b, v i a = x → v j b = x → (r i ↔ r j) := by
  intro i a j b hi hj
  have hmem : ∀ k, Finset.univ.image (v k) ∈ T.tetraComplex.tets := fun k =>
    hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hwalk := T.reflTransGen_starAdj_vertex hM (hmem i) (hmem j)
    (Finset.mem_image.2 ⟨a, Finset.mem_univ a, hi⟩)
    (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hj⟩)
  suffices hall : ∀ g, Relation.ReflTransGen (Bistellar.StarAdj T.tetraComplex.tets {x})
      (Finset.univ.image (v i)) g → ∀ k, Finset.univ.image (v k) = g → (r i ↔ r k) from
    hall _ hwalk j rfl
  intro g hg
  induction hg with
  | refl => exact fun k hk => by rw [hv.inj hk]
  | @tail f g _ hfg ih =>
    rintro k rfl
    obtain ⟨hf, -, hxf, hxk, h3⟩ := hfg
    rw [hv.tets_eq] at hf
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hf
    refine (ih l rfl).trans ?_
    rcases eq_or_ne l k with rfl | hlk
    · rfl
    obtain ⟨p, q, hpq, rfl, rfl, hp⟩ := exists_matched_of_subset h hv hlk h3
      Finset.inter_subset_left Finset.inter_subset_right
    exact hr p q hpq (hp ▸ Finset.mem_inter.2
      ⟨Finset.singleton_subset_iff.1 hxf, Finset.singleton_subset_iff.1 hxk⟩)

/-- A labelling that agrees across the faces at an edge is constant on its tetrahedra. -/
theorem iff_of_forall_matched_edge (r : Fin n → Prop) (x y : Fin T.numVertices) (hxy : x ≠ y)
    (hr : ∀ p q, Matched v p q → x ∈ faceSet v p → y ∈ faceSet v p → (r p.1 ↔ r q.1)) :
    ∀ i a b j c d, v i a = x → v i b = y → v j c = x → v j d = y → (r i ↔ r j) := by
  classical
  intro i a b j c d hia hib hjc hjd
  let lab : Finset (Fin T.numVertices) → ZMod 2 := fun s =>
    if ∃ k, Finset.univ.image (v k) = s ∧ r k then 1 else 0
  have hlab : ∀ k, lab (Finset.univ.image (v k)) = if r k then 1 else 0 := fun k =>
    if_congr ⟨fun ⟨l, hl, hrl⟩ => hv.inj hl ▸ hrl, fun hrk => ⟨k, rfl, hrk⟩⟩ rfl rfl
  have hat : ∀ k (a b : Fin 4), v k a = x → v k b = y →
      Finset.univ.image (v k) ∈ T.tetraComplex.tetsAt {x, y} := fun k a b ha hb =>
    Finset.mem_filter.2 ⟨hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k),
      by simp [Finset.insert_subset_iff, ← ha, ← hb]⟩
  obtain ⟨hs, hsub⟩ := Finset.mem_filter.1 (hat i a b hia hib)
  have := (T.isPseudoManifold_tetraComplex hM).star_connected {x, y}
    ((TetraComplex.mem_edges _).2 ⟨_, hs, hsub, Finset.card_pair hxy⟩) lab
    (fun F hF s hs t ht => by
      obtain ⟨hFK, hxyF⟩ := Finset.mem_filter.1 hF
      obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
      obtain ⟨ht, hFt⟩ := Finset.mem_filter.1 ht
      rw [hv.tets_eq] at hs ht
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
      rcases eq_or_ne k l with rfl | hkl
      · rfl
      obtain ⟨p, q, hpq, rfl, rfl, rfl⟩ := exists_matched_of_subset h hv hkl
        (TetraComplex.card_of_mem_triangles hFK) hFs hFt
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hxyF
      simp only [hlab, hr p q hpq hxyF.1 hxyF.2])
    _ (hat i a b hia hib) _ (hat j c d hjc hjd)
  rw [hlab, hlab] at this
  by_cases hri : r i <;> by_cases hrj : r j <;> simp_all

/-- The link of an inner vertex has the vertices and triangles of a sphere. -/
theorem two_mul_card_neighbours_eq (x : Fin T.numVertices) (hx : ¬ OnBoundary v x) :
    2 * Nat.card {y // y ≠ x ∧ ∃ i a b, v i a = x ∧ v i b = y} =
      Nat.card {i // ∃ a, v i a = x} + 4 := by
  classical
  have hK := T.finite_faces_geometricComplex
  set L := (T.tetraComplex.tets.filter (x ∈ ·)).image (·.erase x) with hLdef
  set L' := linkTriangles hK (unitVertex x) with hL'
  have hL : L' = L.image (·.map unitVertex) := T.linkTriangles_geometricComplex x
  have hvK : ({unitVertex x} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces :=
    ⟨{x}, T.complex.singleton_mem x, Finset.map_singleton _ _⟩
  obtain ⟨hS, -, hbd, hχ⟩ :=
    (isDisc_linkTriangles_or_isSphere hK (hM.of_homeomorph T.spaceHomeo.symm) hvK).resolve_left
      fun hD => hx <| by
    obtain ⟨e, he⟩ := hD.boundary_nonempty
    obtain ⟨he, hdeg⟩ := Finset.mem_filter.1 he
    obtain ⟨q, hq, heq⟩ := Finset.mem_biUnion.1 he
    obtain ⟨heq, he2⟩ := Finset.mem_powersetCard.1 heq
    rw [← hL', hL] at hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨hsK, hxs⟩ := Finset.mem_filter.1 hs
    obtain ⟨w, hw, rfl⟩ := Finset.subset_map_iff.1 heq
    have hxw : x ∉ w := fun hc => Finset.notMem_erase x s (hw hc)
    rw [degree_linkTriangles hK (by simpa using hxw), ← Finset.map_insert] at hdeg
    rw [Finset.card_map] at he2
    have hF3 : (insert x w).card = 3 := by rw [Finset.card_insert_of_notMem hxw, he2]
    have hFs : insert x w ⊆ s := Finset.insert_subset hxs (hw.trans (Finset.erase_subset _ _))
    have hbT : T.tetraComplex.IsBoundaryTriangle (insert x w) :=
      ⟨(TetraComplex.mem_triangles _).2 ⟨s, hsK, hFs, hF3⟩, T.degree_topFaces_map.symm.trans hdeg⟩
    obtain ⟨p, hp, hpF⟩ := (isBoundaryTriangle_iff_exists_partner h hv).1 hbT
    exact ⟨p, hp, hpF ▸ Finset.mem_insert_self x w⟩
  have hinj : Set.InjOn (fun s : Finset (Fin T.numVertices) => s.erase x)
      (T.tetraComplex.tets.filter (x ∈ ·) : Set (Finset (Fin T.numVertices))) := by
    intro s hs t ht e
    rw [Finset.mem_coe, Finset.mem_filter] at hs ht
    rw [← Finset.insert_erase hs.2, ← Finset.insert_erase ht.2]
    exact congrArg (insert x) e
  have hF : Nat.card {i // ∃ a, v i a = x} = L'.card := by
    rw [hL, Finset.card_image_of_injective _ (Finset.map_injective _),
      Finset.card_image_of_injOn hinj, hv.tets_eq, Finset.filter_image,
      Finset.card_image_of_injective _ hv.inj]
    exact Nat.subtype_card _ fun k => by simp [Finset.mem_image]
  have hV : Nat.card {y // y ≠ x ∧ ∃ i a b, v i a = x ∧ v i b = y} =
      (TriangleSurface.vertices L').card := by
    have hV' : TriangleSurface.vertices L' = (L.biUnion id).map unitVertex := by
      ext z
      simp [hL, TriangleSurface.vertices]
      grind
    rw [hV', Finset.card_map]
    refine Nat.subtype_card _ fun y => ?_
    simp only [hLdef, hv.tets_eq, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, id,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨k, rfl⟩, hxk⟩, rfl⟩, hy⟩
      obtain ⟨hne, hy⟩ := Finset.mem_erase.1 hy
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxk
      exact ⟨hne, k, a, b, ha, rfl⟩
    · rintro ⟨hne, k, a, b, ha, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨k, rfl⟩, ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩, rfl⟩,
        Finset.mem_erase.2 ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩⟩
  rw [← hL'] at hS hbd hχ
  -- every edge of the link lies in two of its triangles
  have hdeg : ∀ e ∈ TriangleSurface.edges L', TriangleSurface.degree L' e = 2 := by
    intro e he
    have h1 : TriangleSurface.degree L' e ≠ 1 := fun e1 =>
      Finset.notMem_empty e (hbd ▸ Finset.mem_filter.2 ⟨he, e1⟩)
    have h2 := hS.degree_le e he
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.1 he
    have h3 : 0 < TriangleSurface.degree L' e :=
      Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, (Finset.mem_powersetCard.1 het).1⟩⟩
    change TriangleSurface.degree L' e ≤ 2 at h2
    omega
  have hEF : 2 * (TriangleSurface.edges L').card = 3 * L'.card := by
    have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := TriangleSurface.edges L') (t := L') (fun e q => e ⊆ q)
    have habove : ∀ e ∈ TriangleSurface.edges L',
        (L'.bipartiteAbove (fun e q => e ⊆ q) e).card = 2 := fun e he => hdeg e he
    have hbelow : ∀ q ∈ L',
        ((TriangleSurface.edges L').bipartiteBelow (fun e q => e ⊆ q) q).card = 3 := fun q hq => by
      rw [show (TriangleSurface.edges L').bipartiteBelow (fun e q => e ⊆ q) q =
        q.powersetCard 2 by
          ext e
          simp only [Finset.mem_bipartiteBelow, Finset.mem_powersetCard]
          exact ⟨fun ⟨he, hsub⟩ => ⟨hsub, (TriangleSurface.mem_edges.1 he).1⟩,
            fun ⟨hsub, he⟩ => ⟨TriangleSurface.mem_edges.2 ⟨he, q, hq, hsub⟩, hsub⟩⟩,
        Finset.card_powersetCard, hS.card_eq q hq]
      rfl
    rw [Finset.sum_congr rfl habove, Finset.sum_congr rfl hbelow] at hsum
    simpa [mul_comm] using hsum
  rw [TriangleSurface.eulerChar] at hχ
  omega

end Exterior

variable {τ : SolidTorus → SphereThree} {T : Triangulation (knotExterior τ)} {n : ℕ}
  {v : Fin n → Fin 4 → Fin T.numVertices} (hτ : IsTube τ) (h : IsStageData v)
  (hv : IsListing v T.tetraComplex)

include hτ h hv

/-- **Listed tetrahedra of the exterior of a knot have what the first stage needs.** -/
theorem isExteriorData_of_isListing : Stage.IsExteriorData v := by
  have hM :=
    hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  have := hτ.compactSpace_knotExterior
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := hτ.pathConnectedSpace_knotExterior
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hbd : manifoldBoundary 3 (knotExterior τ) = range hτ.exteriorTorusMap :=
    hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  let g : Torus → Fin T.numVertices → ℝ := fun u =>
    (T.spaceHomeo.symm (hτ.exteriorTorusMap u)).1
  have hg : plBoundary 3 T.geometricComplex.space = range g := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hbd ▸ (T.mem_plBoundary_iff hM ⟨x, hx.1⟩).1 hx
      exact ⟨u, congrArg Subtype.val (T.spaceHomeo.symm_apply_eq.2 hu)⟩
    · rintro ⟨u, rfl⟩
      rw [T.mem_plBoundary_iff hM, Homeomorph.apply_symm_apply, hbd]
      exact mem_range_self u
  have hbconn : IsPreconnected (plBoundary 3 T.geometricComplex.space) := hg ▸
    isPreconnected_range (continuous_subtype_val.comp
      (T.spaceHomeo.symm.continuous.comp hτ.exteriorTorusMap.continuous))
  have hface : ∀ p, partner v p = none → closedSimplex (faceSet v p) ⊆
      plBoundary 3 T.geometricComplex.space := fun p hp =>
    Triangulation.closedSimplex_subset_plBoundary hX
      ((h.isBoundaryTriangle_faceSet_iff hv p).2 hp)
  have hne : ∀ p, (faceSet v p).Nonempty := fun p =>
    Finset.card_pos.1 (by rw [h.card_faceSet]; norm_num)
  have hcovb : ∀ x ∈ plBoundary 3 T.geometricComplex.space,
      ∃ p : {p // partner v p = none}, x ∈ closedSimplex (faceSet v p.1) := fun x hx => by
    obtain ⟨F, hF, hxF⟩ := Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary hX hx
    obtain ⟨p, hp, rfl⟩ := (isBoundaryTriangle_iff_exists_partner h hv).1 hF
    exact ⟨⟨p, hp⟩, hxF⟩
  obtain ⟨⟨p₀, hp₀⟩, -⟩ := hcovb _ (hg ▸ mem_range_self (1, 1))
  refine ⟨iff_of_forall_matched_vertex h hv hM, iff_of_forall_matched_edge h hv hM,
    fun x _ _ _ => two_mul_card_neighbours_eq h hv hM x, ?_, ?_, ?_⟩
  · intro r hr a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩ hra
    have key := iff_of_isPreconnected_closedSimplex (r := fun p => ∀ c ∈ faceSet v p.1, r c)
      (fun p : {p // partner v p = none} => faceSet v p.1) hbconn hcovb (fun p => hface p.1 p.2)
      (fun k l c hk hl => ⟨fun hall d hd => hr _ l.2 c hl d hd (hall c hk),
        fun hall d hd => hr _ k.2 c hk d hd (hall c hl)⟩)
      (k := ⟨p, hp⟩) (l := ⟨q, hq⟩) (hne p) (hne q)
    exact key.1 (fun c hc => hr p hp a ha c hc hra) b hb
  · intro r hr i hri
    refine ⟨p₀, hp₀, ?_⟩
    have hspace : IsPreconnected T.geometricComplex.space := by
      rw [← Subtype.range_coe (s := T.geometricComplex.space),
        ← T.spaceHomeo.symm.surjective.range_comp]
      exact isPreconnected_range (continuous_subtype_val.comp T.spaceHomeo.symm.continuous)
    have hmem : ∀ k, Finset.univ.image (v k) ∈ T.tetraComplex.tets := fun k =>
      hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    refine (iff_of_isPreconnected_closedSimplex (r := r) (fun k => Finset.univ.image (v k))
      hspace (fun x hx => ?_) (fun k x hx => ?_) (fun k l c hk hl => ?_) (k := i) (l := p₀.1)
      (Finset.univ_nonempty.image _) (Finset.univ_nonempty.image _)).1 hri
    · obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨u, hu, rfl⟩ := T.mem_faces_geometricComplex.1 hs
      obtain ⟨t, ht, hut⟩ := Triangulation.exists_tet_superset hX hu
      rw [hv.tets_eq] at ht
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
      rw [convexHull_map_unitVertex] at hxs
      exact ⟨k, hxs.1, fun c hc => hxs.2 c fun hcu => hc (hut hcu)⟩
    · rw [← convexHull_map_unitVertex] at hx
      exact T.geometricComplex.convexHull_subset_space (T.map_mem_faces_geometricComplex.2
        (Triangulation.mem_faces_of_subset_tet (hmem k) subset_rfl
          (Finset.univ_nonempty.image _))) hx
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hk
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hl
      exact iff_of_forall_matched_vertex h hv hM r c
        (fun p q hpq _ => ⟨hr p q hpq, hr q p hpq.symm⟩) k a l b ha hb
  · intro m hm hb
    refine exists_eq_add_of_isExact h hv (hτ.isExact_tetraComplex T
      (fun s hs => Triangulation.exists_tet_superset hX hs) fun u => ?_) m hm hb
    refine Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary hX ?_
    rw [T.mem_plBoundary_iff hM, Homeomorph.apply_symm_apply]
    exact hτ.boundaryTorus_mem_manifoldBoundary u

end NormalSurfaces.Knottedness
