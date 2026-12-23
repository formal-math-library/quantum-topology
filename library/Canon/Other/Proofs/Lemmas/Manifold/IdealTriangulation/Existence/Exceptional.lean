import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Marking
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.TriangleImages
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency

/-!
# Exceptional components of a triangulated surface

The faces of a set closed under gluing make an open and closed part. A face whose three sides are
boundary edges is a component that is a disc, and two faces glued along all three sides, not all
of whose vertices agree, form a component that is a sphere.

## Main results

* `Canon.IdealTriangulation.connectedComponent_eq_faces`: closed sets of faces as components.
* `Canon.IdealTriangulation.nonempty_homeomorph_closedBall_of_boundary_sides`: the disc.
* `Canon.IdealTriangulation.nonempty_homeomorph_twoSphere_of_sides`: the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric Function Topology

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The closed triangles cover the surface. -/
lemma exists_face_eq (x : S.carrier) : ∃ f, ∃ z ∈ stdTriangle, T.face f z = x := by
  set C : Set S.carrier := ⋃ f, T.face f '' stdTriangle
  have hC : IsClosed C := isClosed_iUnion_of_finite fun f =>
    (isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn f)).isClosed
  have hsub : Cᶜ ⊆ (S.marked : Set S.carrier) := fun y hy =>
    (T.mem_marked_or_exists_face y).resolve_right fun ⟨f, z, hz, e⟩ =>
      hy (mem_iUnion.2 ⟨f, z, hz, e⟩)
  by_contra hx
  have hxC : x ∈ Cᶜ := fun h => hx (by simpa [C] using h)
  suffices h : IsOpen ({x} : Set S.carrier) from
    (MarkedSurface.neBot_nhdsWithin_compl x).ne ((isOpen_singleton_iff_punctured_nhds x).1 h)
  have hfin : IsClosed ((S.marked : Set S.carrier) \ {x}) :=
    (S.marked.finite_toSet.sdiff).isClosed
  convert hC.isOpen_compl.sdiff hfin using 1
  exact subset_antisymm (singleton_subset_iff.2 ⟨hxC, fun h => h.2 rfl⟩)
    fun y hy => by_contra fun hne => hy.2 ⟨hsub hy.1, hne⟩

/-- A marked point is the vertex of some corner. -/
lemma exists_corner_of_mem_marked {p : S.carrier} (hp : p ∈ S.marked) :
    ∃ c : Fin T.numFaces × Fin 3, T.face c.1 (stdTriangleVertex (c.2 + 1)) = p := by
  obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq p
  obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hz).1 hp
  exact ⟨(f, n - 1), by simp⟩

/-- A marked point all whose corners have a next one is an inner point. -/
theorem mem_interior_of_forall_exists_nextCorner {p : S.carrier} (hp : p ∈ S.marked)
    (h : ∀ c : Fin T.numFaces × Fin 3, T.face c.1 (stdTriangleVertex (c.2 + 1)) = p →
      ∃ d, T.gluing.NextCorner c d) : p ∈ S.interior := by
  by_contra hpi
  have hb : p ∈ S.boundary := by
    rw [MarkedSurface.boundary, ← ModelWithCorners.compl_interior]
    exact hpi
  obtain ⟨c₀, hc₀⟩ := T.exists_corner_of_mem_marked hp
  classical
  let s : {c : Fin T.numFaces × Fin 3 // T.face c.1 (stdTriangleVertex (c.2 + 1)) = p} →
      {c : Fin T.numFaces × Fin 3 // T.face c.1 (stdTriangleVertex (c.2 + 1)) = p} := fun c =>
    ⟨(h c.1 c.2).choose, (T.face_vertex_eq_of_nextCorner (h c.1 c.2).choose_spec).symm.trans c.2⟩
  have hs : ∀ c n, Relation.ReflTransGen T.gluing.NextCorner c.1 ((s^[n]) c).1 := by
    intro c n
    induction n with
    | zero => exact .refl
    | succ n ih => rw [iterate_succ_apply']; exact ih.tail (h _ ((s^[n]) c).2).choose_spec
  obtain ⟨i, j, hij, e⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n => (s^[n]) ⟨c₀, hc₀⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  set c := (s^[i]) ⟨c₀, hc₀⟩
  refine T.not_transGen_nextCorner_of_mem_boundary (c := c.1) (c.2.symm ▸ hb) ?_
  have hj : (s^[j - i]) c = c := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact e.symm
  obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
  rw [hm, iterate_succ_apply] at hj
  refine Relation.TransGen.head' (h _ c.2).choose_spec ?_
  have h' := hs (s c) m
  rw [hj] at h'
  exact h'

/-- With different sides and different vertices a face map is injective on the closed triangle. -/
theorem injOn_face_stdTriangle {f : Fin T.numFaces} (hs : Injective (T.side f))
    (hv : Injective fun n => T.face f (stdTriangleVertex n)) :
    InjOn (T.face f) stdTriangle := by
  intro z hz w hw h
  rcases mem_stdTriangle_cases hw with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact (T.eq_of_face_eq_interior hz hi h).2
  · obtain ⟨l, hl, hside⟩ := T.exists_side_of_face_mem_inner hz
      (h.symm ▸ (T.face_side f k).mapsTo hk)
    obtain rfl := hs hside
    exact (T.face_side f l).injOn hl hk h
  · obtain ⟨m, rfl⟩ := (T.face_mem_marked_iff hz).1 (h ▸ T.face_vertex_mem_marked f n)
    rw [hv h]

variable {F : Set (Fin T.numFaces)}
  (hF : ∀ p q : Fin T.numFaces × Fin 3, T.side p.1 p.2 = T.side q.1 q.2 → p.1 ∈ F → q.1 ∈ F)
include hF

/-- Corners that follow one another are both in a set closed under gluing or both outside. -/
lemma mem_iff_of_eqvGen {c d : Fin T.numFaces × Fin 3}
    (h : Relation.EqvGen T.gluing.NextCorner c d) : c.1 ∈ F ↔ d.1 ∈ F := by
  induction h with
  | rel a b h => exact ⟨hF a (b.1, b.2 + 1) h.1.symm, hF (b.1, b.2 + 1) a h.1⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

/-- A face outside a set closed under gluing has no point in common with those inside. -/
lemma face_ne_of_mem_of_notMem {f g : Fin T.numFaces} (hf : f ∈ F) (hg : g ∉ F)
    {z w : EuclideanPlane} (hz : z ∈ stdTriangle) (hw : w ∈ stdTriangle) :
    T.face f z ≠ T.face g w := by
  intro h
  rcases mem_stdTriangle_cases hw with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · exact hg ((T.eq_of_face_eq_interior hz hi h).1 ▸ hf)
  · obtain ⟨l, -, hside⟩ := T.exists_side_of_face_mem_inner hz
      (h.symm ▸ (T.face_side g k).mapsTo hk)
    exact hg (hF (f, l) (g, k) hside hf)
  · obtain ⟨m, rfl⟩ := (T.face_mem_marked_iff hz).1 (h ▸ T.face_vertex_mem_marked g n)
    exact hg ((T.mem_iff_of_eqvGen hF (T.eqvGen_nextCorner_of_vertex_eq (c := (f, m - 1))
      (d := (g, n - 1)) (by simpa using h))).1 hf)

/-- The faces of a set closed under gluing make an open and closed part. -/
theorem isClopen_faces : IsClopen (⋃ f ∈ F, T.face f '' stdTriangle) := by
  have hcl : ∀ G : Set (Fin T.numFaces), IsClosed (⋃ f ∈ G, T.face f '' stdTriangle) := fun G =>
    (toFinite G).isClosed_biUnion fun f _ =>
      (isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn f)).isClosed
  refine ⟨hcl F, ?_⟩
  convert (hcl Fᶜ).isOpen_compl using 1
  ext x
  simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨f, hf, z, hz, rfl⟩ g hg ⟨w, hw, e⟩
    exact T.face_ne_of_mem_of_notMem hF hf hg hz hw e.symm
  · intro h
    obtain ⟨f, z, hz, rfl⟩ := T.exists_face_eq x
    exact ⟨f, by_contra fun hf => h f hf ⟨z, hz, rfl⟩, z, hz, rfl⟩

/-- When the part is connected it is a component. -/
theorem connectedComponent_eq_faces {x : S.carrier}
    (hx : x ∈ ⋃ f ∈ F, T.face f '' stdTriangle)
    (hc : IsPreconnected (⋃ f ∈ F, T.face f '' stdTriangle)) :
    connectedComponent x = ⋃ f ∈ F, T.face f '' stdTriangle :=
  subset_antisymm ((T.isClopen_faces hF).connectedComponent_subset hx)
    (hc.subset_connectedComponent hx)

omit hF

/-- A closed face is connected. -/
lemma isPreconnected_image_face (f : Fin T.numFaces) :
    IsPreconnected (T.face f '' stdTriangle) :=
  convex_stdTriangle.isPreconnected.image _ (T.face_continuousOn f)

/-- The marked points on a closed face are its vertices. -/
lemma image_face_inter_marked (f : Fin T.numFaces) :
    T.face f '' stdTriangle ∩ S.marked = range fun n => T.face f (stdTriangleVertex n) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hm⟩
    obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hz).1 hm
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨mem_image_of_mem _ (stdTriangleVertex_mem n), T.face_vertex_mem_marked f n⟩

/-- **A face with three boundary sides is a component, a disc with three marked points.** -/
theorem nonempty_homeomorph_closedBall_of_boundary_sides {f : Fin T.numFaces}
    (h : ∀ n, (T.edge (T.side f n)).IsBoundary) :
    Nonempty (connectedComponent (T.face f (stdTriangleVertex 0)) ≃ₜ closedBall (0 : ℂ) 1) ∧
      connectedComponent (T.face f (stdTriangleVertex 0)) ∩ S.marked =
        range (fun n => T.face f (stdTriangleVertex n)) ∧
      Injective (fun n => T.face f (stdTriangleVertex n)) ∧
      ∀ n, T.face f (stdTriangleVertex n) ∈ S.boundary := by
  have hone : ∀ n q, T.side f n = T.side q.1 q.2 → (f, n) = q := fun n q e => by
    obtain ⟨p, hp⟩ := ncard_eq_one.1 (T.ncard_boundary _ (h n))
    exact (hp.subset (show (f, n) ∈ _ from rfl) : (f, n) = p).trans
      (hp.subset (show q ∈ _ from e.symm)).symm
  have hF : ∀ p q : Fin T.numFaces × Fin 3, T.side p.1 p.2 = T.side q.1 q.2 →
      p.1 ∈ ({f} : Set (Fin T.numFaces)) → q.1 ∈ ({f} : Set (Fin T.numFaces)) := by
    rintro ⟨_, n⟩ q e rfl
    exact (congrArg Prod.fst (hone n q e)).symm
  have hsolo : ∀ {c d}, Relation.EqvGen T.gluing.NextCorner c d →
      (c.1 = f ∨ d.1 = f) → c = d := fun {c d} hcd => by
    induction hcd with
    | rel a b hab =>
      intro hor
      refine absurd ?_ hab.2
      rcases hor with e | e
      · exact (hone a.2 (b.1, b.2 + 1) (by rw [← e]; exact hab.1.symm)).symm.trans
          (Prod.ext e.symm rfl)
      · exact (Prod.ext e rfl : (b.1, b.2 + 1) = (f, b.2 + 1)).trans
          (hone (b.2 + 1) a (by rw [← e]; exact hab.1))
    | refl => exact fun _ => rfl
    | symm _ _ _ ih => exact fun hor => (ih hor.symm).symm
    | trans _ _ _ _ _ i₁ i₂ =>
      rintro (e | e)
      · have e' := i₁ (.inl e); subst e'; exact i₂ (.inl e)
      · have e' := i₂ (.inr e); subst e'; exact i₁ (.inr e)
  have hv : Injective fun n => T.face f (stdTriangleVertex n) := fun m n e => by
    have := hsolo (T.eqvGen_nextCorner_of_vertex_eq (c := (f, m - 1)) (d := (f, n - 1))
      (by simpa using e)) (.inl rfl)
    simpa using congrArg Prod.snd this
  have hi := T.injOn_face_stdTriangle (fun m n e => congrArg Prod.snd (hone m (f, n) e)) hv
  have hA : connectedComponent (T.face f (stdTriangleVertex 0)) = T.face f '' stdTriangle := by
    have := T.connectedComponent_eq_faces hF
      (x := T.face f (stdTriangleVertex 0))
      (by simpa using mem_image_of_mem _ (stdTriangleVertex_mem 0))
      (by simpa using T.isPreconnected_image_face f)
    simpa using this
  refine ⟨?_, hA ▸ T.image_face_inter_marked f, hv, fun n => ?_⟩
  · rw [hA]
    exact nonempty_homeomorph_closedBall_of_injOn (T.face_continuousOn f) hi
  · refine (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.carrier) (n := ∞)
      (by simp)).closure_subset_iff.2 (h n) ?_
    rw [← (T.face_side f n).image_eq]
    refine ((T.face_continuousOn f _ (stdTriangleVertex_mem n)).mono
      (stdTriangleSide_subset n)).mem_closure_image ?_
    rw [← sidePath_image]
    simpa [sidePath] using (continuous_sidePath n).continuousWithinAt.mem_closure_image
      (show (0 : ℝ) ∈ closure (Ioo 0 1) by simp [closure_Ioo])

/-- **Two faces glued along all three sides, with two different vertices, are a component, a
sphere with three marked points.** -/
theorem nonempty_homeomorph_twoSphere_of_sides {f g : Fin T.numFaces} (hne : f ≠ g)
    (hs : Injective (T.side f)) (hfg : ∀ n, ∃ m, T.side g m = T.side f n)
    (hv₂ : ∃ m n, T.face f (stdTriangleVertex m) ≠ T.face f (stdTriangleVertex n)) :
    Nonempty (connectedComponent (T.face f (stdTriangleVertex 0)) ≃ₜ TwoSphere) ∧
      connectedComponent (T.face f (stdTriangleVertex 0)) ⊆ S.interior ∧
      connectedComponent (T.face f (stdTriangleVertex 0)) ∩ S.marked =
        range (fun n => T.face f (stdTriangleVertex n)) ∧
      Injective (fun n => T.face f (stdTriangleVertex n)) := by
  choose σ hσ using hfg
  have hσi : Injective σ := fun m n e =>
    hs ((hσ m).symm.trans ((congrArg (T.side g) e).trans (hσ n)))
  have hσs : Surjective σ := Finite.surjective_of_injective hσi
  have htwo : ∀ n q, T.side f n = T.side q.1 q.2 → q = (f, n) ∨ q = (g, σ n) := fun n q e => by
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f, n))
      (b := (g, σ n)) (c := q) (e := T.side f n) rfl (hσ n) e.symm with e' | e' | e'
    exacts [absurd (congrArg Prod.fst e') hne, .inl e'.symm, .inr e'.symm]
  have hF : ∀ p q : Fin T.numFaces × Fin 3, T.side p.1 p.2 = T.side q.1 q.2 →
      p.1 ∈ ({f, g} : Set (Fin T.numFaces)) → q.1 ∈ ({f, g} : Set (Fin T.numFaces)) := by
    rintro ⟨p, n⟩ q e (rfl | rfl)
    · exact (htwo n q e).imp (congrArg Prod.fst) (congrArg Prod.fst)
    · obtain ⟨m, rfl⟩ := hσs n
      exact (htwo m q ((hσ m).symm.trans e)).imp (congrArg Prod.fst) (congrArg Prod.fst)
  -- the corners of the two faces follow one another in turn
  have nf : ∀ n, T.gluing.NextCorner (f, n) (g, σ n - 1) := fun n =>
    ⟨by simpa [gluing] using hσ n, fun e => hne (congrArg Prod.fst e).symm⟩
  have ng : ∀ n, T.gluing.NextCorner (g, σ n) (f, n - 1) := fun n =>
    ⟨by simpa [gluing] using (hσ n).symm, fun e => hne (congrArg Prod.fst e)⟩
  have eg : ∀ n, T.face f (stdTriangleVertex (n + 1)) = T.face g (stdTriangleVertex (σ n)) :=
    fun n => by simpa using T.face_vertex_eq_of_nextCorner (nf n)
  have ef : ∀ n, T.face g (stdTriangleVertex (σ n + 1)) = T.face f (stdTriangleVertex n) :=
    fun n => by simpa using T.face_vertex_eq_of_nextCorner (ng n)
  have hrev : ∀ n, σ (n + 1) = σ n - 1 := by
    have hkey : ∀ τ : Fin 3 → Fin 3, Injective τ →
        (∀ n, τ (n + 1) = τ n - 1) ∨ ∀ n, τ (n + 1) = τ n + 1 := by decide
    refine (hkey σ hσi).resolve_right fun hpres => ?_
    have hsucc : ∀ n, T.face f (stdTriangleVertex n) = T.face f (stdTriangleVertex (n + 1 + 1)) :=
      fun n => by rw [eg (n + 1), hpres, ef]
    obtain ⟨m, n, hmn⟩ := hv₂
    refine hmn ?_
    have key : ∀ m n : Fin 3, n = m ∨ n = m + 1 + 1 ∨ n = m + 1 + 1 + 1 + 1 := by decide
    rcases key m n with rfl | rfl | rfl
    exacts [rfl, hsucc m, (hsucc m).trans (hsucc _)]
  have hclass : ∀ {c d}, Relation.EqvGen T.gluing.NextCorner c d → ∀ n,
      (c = (f, n) ∨ c = (g, σ n - 1) → d = (f, n) ∨ d = (g, σ n - 1)) ∧
        (d = (f, n) ∨ d = (g, σ n - 1) → c = (f, n) ∨ c = (g, σ n - 1)) := fun {c d} hcd => by
    induction hcd with
    | rel a b hab =>
      intro n
      constructor
      · rintro (rfl | rfl)
        · exact .inr (T.gluing.nextCorner_rightUnique hab (nf n))
        · left
          rw [← hrev] at hab
          exact (T.gluing.nextCorner_rightUnique hab (ng (n + 1))).trans (by simp)
      · rintro (rfl | rfl)
        · right
          rw [← hrev]
          exact T.gluing.nextCorner_leftUnique hab (by simpa using ng (n + 1))
        · exact .inl (T.gluing.nextCorner_leftUnique hab (nf n))
    | refl => exact fun n => ⟨id, id⟩
    | symm _ _ _ ih => exact fun n => (ih n).symm
    | trans _ _ _ _ _ i₁ i₂ =>
      exact fun n => ⟨(i₂ n).1 ∘ (i₁ n).1, (i₁ n).2 ∘ (i₂ n).2⟩
  have hv : Injective fun n => T.face f (stdTriangleVertex n) := fun m n e => by
    rcases (hclass (T.eqvGen_nextCorner_of_vertex_eq (c := (f, m - 1)) (d := (f, n - 1))
      (by simpa using e)) (m - 1)).1 (.inl rfl) with e' | e'
    · simpa using (congrArg Prod.snd e').symm
    · exact absurd (congrArg Prod.fst e') hne
  have hvg : Injective fun n => T.face g (stdTriangleVertex n) := fun m n e => by
    obtain ⟨a, rfl⟩ := hσs m
    obtain ⟨b, rfl⟩ := hσs n
    have e' : T.face g (stdTriangleVertex (σ a)) = T.face g (stdTriangleVertex (σ b)) := e
    rw [← eg, ← eg] at e'
    rw [show a = b by simpa using hv e']
  have hgs : Injective (T.side g) := fun m n e => by
    obtain ⟨a, rfl⟩ := hσs m
    obtain ⟨b, rfl⟩ := hσs n
    rw [hs ((hσ a).symm.trans (e.trans (hσ b)))]
  have hset : (⋃ h ∈ ({f, g} : Set (Fin T.numFaces)), T.face h '' stdTriangle) =
      T.face f '' stdTriangle ∪ T.face g '' stdTriangle := by simp
  have hA := T.connectedComponent_eq_faces hF (x := T.face f (stdTriangleVertex 0))
    (hset ▸ .inl (mem_image_of_mem _ (stdTriangleVertex_mem 0)))
    (hset ▸ (T.isPreconnected_image_face f).union (T.face f (stdTriangleVertex (0 + 1)))
      (mem_image_of_mem _ (stdTriangleVertex_mem _))
      (eg 0 ▸ mem_image_of_mem _ (stdTriangleVertex_mem _)) (T.isPreconnected_image_face g))
  rw [hset] at hA
  have hmark : connectedComponent (T.face f (stdTriangleVertex 0)) ∩ S.marked =
      range fun n => T.face f (stdTriangleVertex n) := by
    rw [hA, union_inter_distrib_right, T.image_face_inter_marked, T.image_face_inter_marked,
      union_eq_left]
    rintro _ ⟨m, rfl⟩
    obtain ⟨n, rfl⟩ := hσs m
    exact ⟨n + 1, eg n⟩
  have hint : ∀ n, (T.edge (T.side f n)).IsInterior := fun n =>
    (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => by
      obtain ⟨p, hp⟩ := ncard_eq_one.1 (T.ncard_boundary _ hb)
      exact hne (congrArg Prod.fst ((hp.subset (show (f, n) ∈ _ from rfl) : (f, n) = p).trans
        (hp.subset (show (g, σ n) ∈ _ from hσ n)).symm))
  have hrim : ∀ h : Fin T.numFaces, (∀ n, ∃ m, T.side h n = T.side f m) →
      T.face h '' stdTriangle ⊆ (S.marked : Set S.carrier) ∪ T.openFace h ∪
        ⋃ m, (T.edge (T.side f m)).inner := by
    rintro h hh _ ⟨z, hz, rfl⟩
    rcases mem_stdTriangle_cases hz with hz' | ⟨k, hk⟩ | ⟨n, rfl⟩
    · exact .inl (.inr ⟨z, hz', rfl⟩)
    · obtain ⟨m, hm⟩ := hh k
      exact .inr (mem_iUnion.2 ⟨m, hm ▸ (T.face_side h k).mapsTo hk⟩)
    · exact .inl (.inl (T.face_vertex_mem_marked h n))
  have hgf : ∀ m, ∃ n, T.side g m = T.side f n := fun m => by
    obtain ⟨n, rfl⟩ := hσs m
    exact ⟨n, hσ n⟩
  have hsub : connectedComponent (T.face f (stdTriangleVertex 0)) ⊆ S.interior := by
    intro x hx
    by_cases hm : x ∈ (S.marked : Set S.carrier)
    · obtain ⟨n, rfl⟩ := hmark.subset ⟨hx, hm⟩
      refine T.mem_interior_of_forall_exists_nextCorner hm fun c hc => ?_
      rcases (hclass (T.eqvGen_nextCorner_of_vertex_eq (c := (f, n - 1)) (d := c)
        (by simpa using hc.symm)) (n - 1)).1 (.inl rfl) with rfl | rfl
      · exact ⟨_, nf _⟩
      · rw [← hrev]; exact ⟨_, ng _⟩
    · rw [hA] at hx
      rcases hx with hx | hx
      all_goals
        rcases (hrim _ (by first | exact fun n => ⟨n, rfl⟩ | exact hgf) hx) with
          (h | ⟨z, hz, rfl⟩) | h
        · exact absurd h hm
        · exact T.face_mem_interior _ hz
        · obtain ⟨m, h⟩ := mem_iUnion.1 h
          exact hint m h
  refine ⟨?_, hsub, hmark, hv⟩
  rw [hA]
  refine nonempty_homeomorph_twoSphere_of_two_triangles (T.face_continuousOn f)
    (T.injOn_face_stdTriangle hs hv) (T.face_continuousOn g) (T.injOn_face_stdTriangle hgs hvg)
    (subset_antisymm ?_ ?_) ?_
  · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
    rcases (mem_stdTriangle_cases hz).resolve_left hzi with ⟨k, hk⟩ | ⟨n, rfl⟩
    · obtain ⟨w, hw, e⟩ := (T.face_side g (σ k)).surjOn (hσ k ▸ (T.face_side f k).mapsTo hk)
      exact ⟨w, stdTriangleSide_subset_boundary _ hw, e⟩
    · exact ⟨_, stdTriangleVertex_mem_boundary _, ef n⟩
  · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
    rcases (mem_stdTriangle_cases hz).resolve_left hzi with ⟨k, hk⟩ | ⟨n, rfl⟩
    · obtain ⟨m, hm⟩ := hgf k
      obtain ⟨w, hw, e⟩ := (T.face_side f m).surjOn (hm ▸ (T.face_side g k).mapsTo hk)
      exact ⟨w, stdTriangleSide_subset_boundary _ hw, e⟩
    · obtain ⟨a, rfl⟩ := hσs n
      exact ⟨_, stdTriangleVertex_mem_boundary _, eg a⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact hne (T.eq_of_face_eq_interior hw hz e).1.symm

end IdealTriangulation

end Canon
