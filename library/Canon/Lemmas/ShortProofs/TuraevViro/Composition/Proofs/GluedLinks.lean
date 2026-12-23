/-
Two relative complexes glued along their common end form a manifold with boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.LinkGluing
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.TuraevViro.Extended.Composition.Composite

/-!
# The links of a vertical union of relative complexes

Let relative complexes from `S` to `S'` and from `S'` to `S''` be glued along `S'`.  The link of
a vertex outside `S'` is its link in one piece.  At a vertex of `S'` the links in the two pieces
are discs, which meet in the link of the vertex in `S'`: the whole rim of both, so that they make
a sphere, when the vertex is off the circles, and an arc of both rims, the other arc being the
link in `S`, or `S''`, when it is on one, so that they make a disc.

## Main results

* `isCombinatorialManifoldWithBoundary_glued`: the union is a manifold with boundary.
-/

noncomputable section

open Function Set Geometry Geometry.SimplicialComplex PreAbstractSimplicialComplex TuraevViro

namespace ShortProofs.TuraevViroExtended

variable {n n' n'' m m' m'' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι → Fin n''}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L' : PreAbstractSimplicialComplex (Fin m')} {Q' : Set (Fin 4 → Fin m')}
  {L'' : PreAbstractSimplicialComplex (Fin m'')}
  {W : RelativeComplex S S' L Q} {W' : RelativeComplex S' S'' L' Q'}
  {f : Fin m → Fin m''} {g : Fin m' → Fin m''}
  (h : TuraevViro.Excision.IsPushout K' L L' L'' W.target W'.source f g)

/-- A set in the link of a vertex, with the vertex added. -/
theorem insert_mem_of_mem_link {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {a : Fin p}
    {t : Finset (Fin p)} (ht : t ∈ (A.link {a}).faces) : insert a t ∈ A.faces ∧ a ∉ t := by
  refine ⟨?_, Finset.disjoint_singleton_right.1 ht.2.1⟩
  rw [Finset.insert_eq, Finset.union_comm]
  exact ht.2.2

/-- A simplex through a vertex gives one of the link. -/
theorem mem_link_of_insert_mem {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {a : Fin p}
    {t : Finset (Fin p)} (hne : t.Nonempty) (ha : a ∉ t) (ht : insert a t ∈ A.faces) :
    t ∈ (A.link {a}).faces := by
  refine ⟨hne, Finset.disjoint_singleton_right.2 ha, ?_⟩
  rwa [Finset.union_comm, ← Finset.insert_eq]

/-- Off the common subcomplex the link in a union is the image of the link in the part. -/
theorem link_eq_map_link {a b c d : ℕ} {J : PreAbstractSimplicialComplex (Fin c)}
    {A : PreAbstractSimplicialComplex (Fin a)} {B : PreAbstractSimplicialComplex (Fin b)}
    {D : PreAbstractSimplicialComplex (Fin d)} {i : Fin c → Fin a} {j : Fin c → Fin b}
    {f : Fin a → Fin d} {g : Fin b → Fin d}
    (h : TuraevViro.Excision.IsPushout J A B D i j f g) {x : Fin a} (hx : x ∉ Set.range i) :
    (D.link {f x}).faces = (fun t => t.image f) '' (A.link {x}).faces := by
  have hf := h.strictMono_inl.injective
  ext s
  constructor
  · intro hs
    obtain ⟨hins, hxs⟩ := insert_mem_of_mem_link hs
    rcases (h.faces_iff _).1 hins with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · obtain ⟨t', ht', hts⟩ := Finset.subset_image_iff.1
        (he.symm ▸ Finset.subset_insert _ _ : s ⊆ t.image f)
      subst hts
      have hxt : x ∉ t' := fun hh => hxs (Finset.mem_image_of_mem f hh)
      have : t = insert x t' := Finset.image_injective hf (by rw [he, Finset.image_insert])
      exact ⟨t', mem_link_of_insert_mem (Finset.image_nonempty.1 hs.1) hxt (this ▸ ht), rfl⟩
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_insert_self (f x) s)
      obtain ⟨z, hz, -⟩ := h.exists_eq_of_vertex hy.symm
      exact absurd ⟨z, hz⟩ hx
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hins, hxt⟩ := insert_mem_of_mem_link ht
    refine mem_link_of_insert_mem (ht.1.image f) (fun hh => hxt ?_) ?_
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hh
      exact hf he ▸ hy
    · rw [← Finset.image_insert]
      exact h.image_inl_mem _ hins

/-- At a common vertex the link in a union is the union of the images of the two links. -/
theorem link_eq_union_map_link {a b c d : ℕ} {J : PreAbstractSimplicialComplex (Fin c)}
    {A : PreAbstractSimplicialComplex (Fin a)} {B : PreAbstractSimplicialComplex (Fin b)}
    {D : PreAbstractSimplicialComplex (Fin d)} {i : Fin c → Fin a} {j : Fin c → Fin b}
    {f : Fin a → Fin d} {g : Fin b → Fin d}
    (h : TuraevViro.Excision.IsPushout J A B D i j f g) (z : Fin c) :
    (D.link {f (i z)}).faces =
        (fun t => t.image f) '' (A.link {i z}).faces ∪
          (fun t => t.image g) '' (B.link {j z}).faces ∧
      (fun t => t.image f) '' (A.link {i z}).faces ∩
          (fun t => t.image g) '' (B.link {j z}).faces =
        (fun t => t.image (f ∘ i)) '' (J.link {z}).faces := by
  have hf := h.strictMono_inl.injective
  have hg := h.strictMono_inr.injective
  constructor
  · ext s
    constructor
    · intro hs
      obtain ⟨hins, hxs⟩ := insert_mem_of_mem_link hs
      rcases (h.faces_iff _).1 hins with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
      · obtain ⟨t', ht', hts⟩ := Finset.subset_image_iff.1
          (he.symm ▸ Finset.subset_insert _ _ : s ⊆ t.image f)
        subst hts
        have : t = insert (i z) t' := Finset.image_injective hf (by rw [he, Finset.image_insert])
        exact Or.inl ⟨t', mem_link_of_insert_mem (Finset.image_nonempty.1 hs.1)
          (fun hh => hxs (Finset.mem_image_of_mem f hh)) (this ▸ ht), rfl⟩
      · rw [h.comp_eq] at he hxs
        obtain ⟨t', ht', hts⟩ := Finset.subset_image_iff.1
          (he.symm ▸ Finset.subset_insert _ _ : s ⊆ t.image g)
        subst hts
        have : t = insert (j z) t' := Finset.image_injective hg (by rw [he, Finset.image_insert])
        exact Or.inr ⟨t', mem_link_of_insert_mem (Finset.image_nonempty.1 hs.1)
          (fun hh => hxs (Finset.mem_image_of_mem g hh)) (this ▸ ht), rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> obtain ⟨hins, hxt⟩ := insert_mem_of_mem_link ht
      · refine mem_link_of_insert_mem (ht.1.image f) (fun hh => hxt ?_) ?_
        · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hh
          exact hf he ▸ hy
        · rw [← Finset.image_insert]
          exact h.image_inl_mem _ hins
      · rw [h.comp_eq]
        refine mem_link_of_insert_mem (ht.1.image g) (fun hh => hxt ?_) ?_
        · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hh
          exact hg he ▸ hy
        · rw [← Finset.image_insert]
          exact h.image_inr_mem _ hins
  · ext s
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, ⟨t', ht', he⟩⟩
      obtain ⟨hins, hzt⟩ := insert_mem_of_mem_link ht
      obtain ⟨u, hu, hue⟩ := h.common _ hins _ (insert_mem_of_mem_link ht').1 (by
        rw [Finset.image_insert, Finset.image_insert, h.comp_eq]
        exact congrArg _ he.symm)
      have hzu : z ∈ u := by
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 (hue.symm ▸ Finset.mem_insert_self (i z) t)
        exact h.strictMono_left.injective hwe ▸ hw
      have hue' : (u.erase z).image i = t := by
        rw [Finset.image_erase h.strictMono_left.injective, hue, Finset.erase_insert hzt]
      refine ⟨u.erase z, mem_link_of_insert_mem ?_ (Finset.notMem_erase _ _) ?_, ?_⟩
      · exact Finset.image_nonempty.1 (hue'.symm ▸ ht.1)
      · rwa [Finset.insert_erase hzu]
      · dsimp only
        rw [← Finset.image_image, hue']
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hins, hzu⟩ := insert_mem_of_mem_link hu
      refine ⟨⟨u.image i, mem_link_of_insert_mem (hu.1.image i) (fun hh => hzu ?_) ?_,
          Finset.image_image⟩,
        ⟨u.image j, mem_link_of_insert_mem (hu.1.image j) (fun hh => hzu ?_) ?_, ?_⟩⟩
      · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hh
        exact h.strictMono_left.injective he ▸ hy
      · rw [← Finset.image_insert]
        exact h.image_left_mem _ hins
      · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hh
        exact h.strictMono_right.injective he ▸ hy
      · rw [← Finset.image_insert]
        exact h.image_right_mem _ hins
      · dsimp only
        rw [Finset.image_image]
        exact Finset.image_congr fun y _ => (h.comp_eq y).symm

open Classical in
/-- The links of a relative complex are spheres and balls. -/
theorem link_sphere_or_ball (W : RelativeComplex S S' L Q) (a : Fin m) :
    (standardRealization (L.link {a})).IsCombinatorialSphere 2 ∨
      (standardRealization (L.link {a})).IsCombinatorialBall 2 := by
  have hL := isBasisRealization_standard L
  have hM := (hL.isCombinatorialManifoldWithBoundary_iff 3).2 (by convert W.isManifold)
  have hv := hM.2 (Pi.single a 1) ((hL.single_mem_vertices_iff a).2 (W.singleton_mem a))
  have he : (standardRealization L).link {Pi.single a 1} = standardRealization (L.link {a}) :=
    SimplicialComplex.ext ((hL.link a).trans (isBasisRealization_standard (L.link {a})).symm)
  rwa [he] at hv

/-- A simplex of the link of a vertex lies below a free edge of it exactly when, with the vertex,
it lies in a free triangle. -/
theorem exists_free_edge_iff {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {a : Fin p}
    {t : Finset (Fin p)} (hne : t.Nonempty) (hat : a ∉ t) :
    (t ∈ (A.link {a}).faces ∧ ∃ e ∈ (A.link {a}).faces, t ⊆ e ∧ e.card = 2 ∧
        ∃! w, w ∈ (A.link {a}).faces ∧ e ⊆ w ∧ w.card = 3) ↔
      insert a t ∈ A.faces ∧ ∃ u ∈ A.faces, insert a t ⊆ u ∧ u.card = 3 ∧
        ∃! w, w ∈ A.faces ∧ u ⊆ w ∧ w.card = 4 := by
  constructor
  · rintro ⟨ht, e, he, hte, hec, w, ⟨hw, hew, hwc⟩, huniq⟩
    obtain ⟨hine, hae⟩ := insert_mem_of_mem_link he
    obtain ⟨hinw, haw⟩ := insert_mem_of_mem_link hw
    refine ⟨(insert_mem_of_mem_link ht).1, insert a e, hine, Finset.insert_subset_insert _ hte,
      by rw [Finset.card_insert_of_notMem hae, hec], insert a w, ⟨hinw,
        Finset.insert_subset_insert _ hew, by rw [Finset.card_insert_of_notMem haw, hwc]⟩, ?_⟩
    rintro w' ⟨hw', hew', hwc'⟩
    have haw' : a ∈ w' := hew' (Finset.mem_insert_self a e)
    have hne' : (w'.erase a).card = 3 := by rw [Finset.card_erase_of_mem haw', hwc']
    rw [← huniq (w'.erase a) ⟨mem_link_of_insert_mem (Finset.card_pos.1 (by omega))
      (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase haw']), fun y hy =>
      Finset.mem_erase.2 ⟨fun hya => hae (hya ▸ hy), hew' (Finset.mem_insert_of_mem hy)⟩, hne'⟩,
      Finset.insert_erase haw']
  · rintro ⟨ht, u, hu, htu, huc, w, ⟨hw, huw, hwc⟩, huniq⟩
    have hau : a ∈ u := htu (Finset.mem_insert_self a t)
    have haw : a ∈ w := huw hau
    have huc' : (u.erase a).card = 2 := by rw [Finset.card_erase_of_mem hau, huc]
    have hwc' : (w.erase a).card = 3 := by rw [Finset.card_erase_of_mem haw, hwc]
    refine ⟨mem_link_of_insert_mem hne hat ht, u.erase a,
      mem_link_of_insert_mem (Finset.card_pos.1 (by omega)) (Finset.notMem_erase _ _)
        (by rwa [Finset.insert_erase hau]),
      fun y hy => Finset.mem_erase.2 ⟨fun hya => hat (hya ▸ hy), htu (Finset.mem_insert_of_mem hy)⟩,
      huc', w.erase a, ⟨mem_link_of_insert_mem (Finset.card_pos.1 (by omega))
        (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase haw]),
        Finset.erase_subset_erase a huw, hwc'⟩, ?_⟩
    rintro w' ⟨hw', huw', hwc''⟩
    obtain ⟨hinw, haw'⟩ := insert_mem_of_mem_link hw'
    rw [← huniq (insert a w') ⟨hinw, fun y hy => ?_, by
      rw [Finset.card_insert_of_notMem haw', hwc'']⟩, Finset.erase_insert haw']
    rcases eq_or_ne y a with rfl | hya
    exacts [Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (huw' (Finset.mem_erase.2 ⟨hya, hy⟩))]

open Classical in
/-- The faces below the free edges of the link of a vertex of an end are the links of the vertex
in the ends. -/
theorem free_link_iff (W : RelativeComplex S S' L Q) (a : Fin m) (t : Finset (Fin m)) :
    (t ∈ (L.link {a}).faces ∧ ∃ e ∈ (L.link {a}).faces, t ⊆ e ∧ e.card = 2 ∧
        ∃! w, w ∈ (L.link {a}).faces ∧ e ⊆ w ∧ w.card = 3) ↔
      (∃ x, W.source x = a ∧ ∃ s ∈ (K.link {x}).faces, s.image W.source = t) ∨
        ∃ c, W.target c = a ∧ ∃ s ∈ (K'.link {c}).faces, s.image W.target = t := by
  constructor
  · intro ht
    obtain ⟨hins, hat⟩ := insert_mem_of_mem_link ht.1
    have hb := (exists_free_edge_iff ht.1.1 hat).1 ht
    rcases (W.boundary_faces _).1 ((mem_boundary_onFinsupp_iff L _).2 hb) with
      ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    all_goals
      obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_insert_self a t)
    · refine Or.inl ⟨x, hxa, s.erase x, ?_, ?_⟩
      · refine mem_link_of_insert_mem ?_ (Finset.notMem_erase _ _)
          (by rwa [Finset.insert_erase hx])
        refine Finset.image_nonempty (f := W.source).1 ?_
        rw [Finset.image_erase W.source_strictMono.injective, he, hxa, Finset.erase_insert hat]
        exact ht.1.1
      · rw [Finset.image_erase W.source_strictMono.injective, he, hxa, Finset.erase_insert hat]
    · refine Or.inr ⟨x, hxa, s.erase x, ?_, ?_⟩
      · refine mem_link_of_insert_mem ?_ (Finset.notMem_erase _ _)
          (by rwa [Finset.insert_erase hx])
        refine Finset.image_nonempty (f := W.target).1 ?_
        rw [Finset.image_erase W.target_strictMono.injective, he, hxa, Finset.erase_insert hat]
        exact ht.1.1
      · rw [Finset.image_erase W.target_strictMono.injective, he, hxa, Finset.erase_insert hat]
  · rintro (⟨x, rfl, s, hs, rfl⟩ | ⟨x, rfl, s, hs, rfl⟩) <;>
      obtain ⟨hins, hxs⟩ := insert_mem_of_mem_link hs
    · have hat : W.source x ∉ s.image W.source := fun hh => hxs
        ((W.source_strictMono.injective.mem_finset_image).1 hh)
      refine (exists_free_edge_iff (hs.1.image _) hat).2 ?_
      have := (mem_boundary_onFinsupp_iff L _).1 ((W.boundary_faces _).2 (Or.inl ⟨_, hins, rfl⟩))
      rwa [Finset.image_insert] at this
    · have hat : W.target x ∉ s.image W.target := fun hh => hxs
        ((W.target_strictMono.injective.mem_finset_image).1 hh)
      refine (exists_free_edge_iff (hs.1.image _) hat).2 ?_
      have := (mem_boundary_onFinsupp_iff L _).1 ((W.boundary_faces _).2 (Or.inr ⟨_, hins, rfl⟩))
      rwa [Finset.image_insert] at this

/-- The link of a vertex of a surface contains an edge. -/
theorem exists_edge_mem_link (S : DiscClosure K P v) (x : Fin n) :
    ∃ s ∈ (K.link {x}).faces, s.card = 2 := by
  obtain ⟨u, hu, hxu, hu3⟩ := exists_triangle_superset S (S.singleton_mem_faces x)
  rw [Finset.singleton_subset_iff] at hxu
  have hc : (u.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxu, hu3]
  exact ⟨_, mem_link_of_insert_mem (Finset.card_pos.1 (by omega)) (Finset.notMem_erase _ _)
    (by rwa [Finset.insert_erase hxu]), hc⟩

/-- The link of a vertex of an end is a disc. -/
theorem isCombinatorialBall_link_of_end (W : RelativeComplex S S' L Q) {a : Fin m}
    (ha : a ∈ Set.range W.source ∨ a ∈ Set.range W.target) :
    (standardRealization (L.link {a})).IsCombinatorialBall 2 := by
  obtain ⟨t, ht, htc⟩ : ∃ t, (t ∈ (L.link {a}).faces ∧ ∃ e ∈ (L.link {a}).faces, t ⊆ e ∧
      e.card = 2 ∧ ∃! w, w ∈ (L.link {a}).faces ∧ e ⊆ w ∧ w.card = 3) ∧ t.card = 2 := by
    rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨s, hs, hsc⟩ := exists_edge_mem_link S x
      exact ⟨_, (free_link_iff W _ _).2 (Or.inl ⟨x, rfl, s, hs, rfl⟩),
        (Finset.card_image_of_injective _ W.source_strictMono.injective).trans hsc⟩
    · obtain ⟨s, hs, hsc⟩ := exists_edge_mem_link S' x
      exact ⟨_, (free_link_iff W _ _).2 (Or.inr ⟨x, rfl, s, hs, rfl⟩),
        (Finset.card_image_of_injective _ W.target_strictMono.injective).trans hsc⟩
  obtain ⟨e, he, hte, hec, hfree⟩ := ht.2
  exact isCombinatorialBall_of_card_two_free (link_sphere_or_ball W a) he hec hfree

/-- The rim of the moved link of a vertex is the moved union of its links in the two ends. -/
theorem space_boundary_map_link (W : RelativeComplex S S' L Q) (a : Fin m) {p : ℕ}
    {φ : Fin m → Fin p} (hφ : Injective φ) (E : PreAbstractSimplicialComplex (Fin p))
    (hE : ∀ t, t ∈ E.faces ↔ ∃ s, ((∃ x, W.source x = a ∧ ∃ r ∈ (K.link {x}).faces,
        r.image W.source = s) ∨ ∃ c, W.target c = a ∧ ∃ r ∈ (K'.link {c}).faces,
          r.image W.target = s) ∧ s.image φ = t) :
    ((standardRealization ((L.link {a}).map φ)).boundary 2).space =
      (standardRealization E).space := by
  refine space_boundary_standard 2 fun t => (hE t).trans ?_
  simp only [← free_link_iff W a]
  have hinj := Finset.image_injective hφ
  have hc : ∀ s : Finset (Fin m), (s.image φ).card = s.card :=
    fun s => Finset.card_image_of_injective s hφ
  constructor
  · rintro ⟨s, ⟨hs, e, he, hse, hec, w, ⟨hw, hew, hwc⟩, huniq⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, _, ⟨e, he, rfl⟩, Finset.image_subset_image hse, (hc e).trans hec,
      w.image φ, ⟨⟨w, hw, rfl⟩, Finset.image_subset_image hew, (hc w).trans hwc⟩, ?_⟩
    rintro _ ⟨⟨w', hw', rfl⟩, hew', hwc'⟩
    rw [huniq w' ⟨hw', (Finset.image_subset_image_iff hφ).1 hew', (hc w').symm.trans hwc'⟩]
  · rintro ⟨⟨s, hs, rfl⟩, _, ⟨e, he, rfl⟩, hse, hec, _, ⟨⟨w, hw, rfl⟩, hew, hwc⟩, huniq⟩
    refine ⟨s, ⟨hs, e, he, (Finset.image_subset_image_iff hφ).1 hse, (hc e).symm.trans hec, w,
      ⟨hw, (Finset.image_subset_image_iff hφ).1 hew, (hc w).symm.trans hwc⟩,
      fun w' ⟨hw', hew', hwc'⟩ => hinj ?_⟩, rfl⟩
    exact huniq _ ⟨⟨w', hw', rfl⟩, Finset.image_subset_image hew', (hc w').trans hwc'⟩

/-- A vertex on a circle starts a side of a disc. -/
theorem exists_disc_dart {c : Fin n} (hc : S.SubsetSide {c}) :
    ∃ d : K.Dart, d.1.1 = c ∧ ∃ j, S.face d = Sum.inr j := by
  obtain ⟨j, d, hd, hcd⟩ := hc
  have hface : S.face d = Sum.inr j :=
    (StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr j) d).1 hd
  rw [Finset.singleton_subset_iff] at hcd
  rcases Finset.mem_insert.1 hcd with h₁ | h₂
  · exact ⟨d, h₁.symm, j, hface⟩
  · refine ⟨(S.rot⁻¹ * Dart.flip K) d, ?_, j,
      ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hface⟩
    have hr := (S.vert_eq_iff (S.rot⁻¹ (d.swap)) d.swap).2 ⟨1, by simp⟩
    exact hr.trans (Finset.mem_singleton.1 h₂).symm

/-- The circle neighbours of a vertex are carried to those of the same vertex on the other
surface. -/
theorem exists_circleNeighbour_target (W : RelativeComplex S S' L Q) {x w : Fin n}
    (hw : IsCircleNeighbour S x w) {c : Fin n'} (hc : W.target c = W.source x) :
    ∃ w', IsCircleNeighbour S' c w' ∧ W.target w' = W.source w := by
  obtain ⟨d, ⟨j, hj⟩, hd⟩ := hw
  obtain ⟨d', hd', h₁, h₂⟩ := W.exists_side_target
    ((StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr j) d).2 hj)
  have hj' : S'.face d' = Sum.inr j :=
    (StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d').1 hd'
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d'.1.2, ⟨d', ⟨j, hj'⟩, Or.inl ⟨W.target_strictMono.injective (h₁.trans hc.symm), rfl⟩⟩,
      h₂⟩
  · exact ⟨d'.1.1, ⟨d', ⟨j, hj'⟩, Or.inr ⟨W.target_strictMono.injective (h₂.trans hc.symm), rfl⟩⟩,
      h₁⟩

/-- The circle neighbours of a vertex of the target come from those on the source. -/
theorem exists_circleNeighbour_source (W : RelativeComplex S S' L Q) {c w : Fin n'}
    (hw : IsCircleNeighbour S' c w) {x : Fin n} (hc : W.source x = W.target c) :
    ∃ w', IsCircleNeighbour S x w' ∧ W.source w' = W.target w := by
  obtain ⟨d, ⟨j, hj⟩, hd⟩ := hw
  obtain ⟨d', hd', h₁, h₂⟩ := W.exists_side_source
    ((StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d).2 hj)
  have hj' : S.face d' = Sum.inr j :=
    (StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr j) d').1 hd'
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d'.1.2, ⟨d', ⟨j, hj'⟩, Or.inl ⟨W.source_strictMono.injective (h₁.trans hc.symm), rfl⟩⟩,
      h₂⟩
  · exact ⟨d'.1.1, ⟨d', ⟨j, hj'⟩, Or.inr ⟨W.source_strictMono.injective (h₂.trans hc.symm), rfl⟩⟩,
      h₁⟩

/-- A circle neighbour spans an edge with the vertex. -/
theorem singleton_mem_link_of_circleNeighbour {x w : Fin n} (hw : IsCircleNeighbour S x w) :
    {w} ∈ (K.link {x}).faces := by
  obtain ⟨d, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw
  · exact mem_link_of_insert_mem (Finset.singleton_nonempty _)
      (by simpa using d.2.1) d.2.2
  · refine mem_link_of_insert_mem (Finset.singleton_nonempty _)
      (by simpa using d.2.1.symm) ?_
    rw [Finset.pair_comm]
    exact d.2.2

include h in
/-- The moved links of a circle vertex in the middle and in the last surface meet in its two
neighbours on the circle. -/
theorem inter_links_eq (c : Fin n') {x : Fin n''} (hx : W'.target x = W'.source c) :
    (fun t => t.image (f ∘ W.target)) '' (K'.link {c}).faces ∩
        (fun t => t.image (g ∘ W'.target)) '' (K''.link {x}).faces =
      (fun w => ({f (W.target w)} : Finset (Fin m''))) '' {w | IsCircleNeighbour S' c w} := by
  have hfg : f ∘ W.target = g ∘ W'.source := funext h.comp_eq
  ext s
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, t', ht', he⟩
    obtain ⟨hins, hct⟩ := insert_mem_of_mem_link ht
    obtain ⟨hins', hxt⟩ := insert_mem_of_mem_link ht'
    have he' : t'.image W'.target = t.image W'.source := by
      refine Finset.image_injective h.strictMono_inr.injective ?_
      rw [Finset.image_image, Finset.image_image, ← hfg]
      exact he
    obtain ⟨j, d, hd, hsub⟩ := (W'.exists_target_iff_subset_side hins).1
      ⟨_, hins', by rw [Finset.image_insert, Finset.image_insert, hx, he']⟩
    have hface : S'.face d = Sum.inr j :=
      (StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d).1 hd
    obtain ⟨w, hw⟩ : ∃ w, t = {w} := Finset.card_eq_one.1 (by
      have h₁ := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_insert_of_notMem hct] at h₁
      have := ht.1.card_pos
      omega)
    subst hw
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at hsub hct
    refine ⟨w, ⟨d, ⟨j, hface⟩, ?_⟩, by simp⟩
    grind
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨{w}, singleton_mem_link_of_circleNeighbour hw, by simp⟩, ?_⟩
    obtain ⟨w', hw', he⟩ := exists_circleNeighbour_target W' hw hx
    exact ⟨{w'}, singleton_mem_link_of_circleNeighbour hw', by simp [he, h.comp_eq]⟩

include h in
/-- The link of a vertex of the middle surface in the union. -/
theorem link_middle_sphere_or_ball (c : Fin n') :
    (standardRealization (L''.link {f (W.target c)})).IsCombinatorialSphere 2 ∨
      (standardRealization (L''.link {f (W.target c)})).IsCombinatorialBall 2 := by
  classical
  obtain ⟨hR, hI⟩ := link_eq_union_map_link h c
  set a := W.target c
  set b := W'.source c
  set A := (L.link {a}).map f
  set B := (L'.link {b}).map g
  set C := (K'.link {c}).map (f ∘ W.target) with hCdef
  have hf := h.strictMono_inl.injective
  have hg := h.strictMono_inr.injective
  have hA : (standardRealization A).IsCombinatorialBall 2 :=
    (isCombinatorialSphere_and_ball_image hf rfl).2
      (isCombinatorialBall_link_of_end W (Or.inr ⟨c, rfl⟩))
  have hB : (standardRealization B).IsCombinatorialBall 2 :=
    (isCombinatorialSphere_and_ball_image hg rfl).2
      (isCombinatorialBall_link_of_end W' (Or.inl ⟨c, rfl⟩))
  have hCA : C.faces = A.faces ∩ B.faces := hI.symm
  have hfg : f ∘ W.target = g ∘ W'.source := funext h.comp_eq
  by_cases hb : b ∈ Set.range W'.target
  · right
    obtain ⟨x, hx⟩ := hb
    set D := (K''.link {x}).map (g ∘ W'.target) with hDdef
    obtain ⟨y, hy⟩ := (RelativeComplex.IsComposite.mem_range_source_iff_mem_range_target W W' c).2
      ⟨x, hx⟩
    have hBrim : ((standardRealization B).boundary 2).space =
        (standardRealization C).space ∪ (standardRealization D).space := by
      refine (space_boundary_map_link W' b hg (C ⊔ D) fun t => ?_).trans
        (space_standard_union (P := C) (Q := D) rfl)
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨_, Or.inl ⟨c, rfl, r, hr, rfl⟩, by rw [Finset.image_image, hfg]⟩
        · exact ⟨_, Or.inr ⟨x, hx, r, hr, rfl⟩, Finset.image_image⟩
      · rintro ⟨_, ⟨c', hc', r, hr, rfl⟩ | ⟨x', hx', r, hr, rfl⟩, rfl⟩
        · obtain rfl := W'.source_strictMono.injective hc'
          exact Or.inl ⟨r, hr, by rw [Finset.image_image, hfg]⟩
        · obtain rfl := W'.target_strictMono.injective (hx'.trans hx.symm)
          exact Or.inr ⟨r, hr, Finset.image_image.symm⟩
    have hArim : (standardRealization C).space ⊆ ((standardRealization A).boundary 2).space := by
      set E := (K.link {y}).map (f ∘ W.source)
      rw [space_boundary_map_link W a hf (C ⊔ E) fun t => ?_,
        space_standard_union (R := C ⊔ E) (P := C) (Q := E) rfl]
      · exact Set.subset_union_left
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact ⟨_, Or.inr ⟨c, rfl, r, hr, rfl⟩, Finset.image_image⟩
        · exact ⟨_, Or.inl ⟨y, hy, r, hr, rfl⟩, Finset.image_image⟩
      · rintro ⟨_, ⟨y', hy', r, hr, rfl⟩ | ⟨c', hc', r, hr, rfl⟩, rfl⟩
        · obtain rfl := W.source_strictMono.injective (hy'.trans hy.symm)
          exact Or.inr ⟨r, hr, Finset.image_image.symm⟩
        · obtain rfl := W.target_strictMono.injective hc'
          exact Or.inl ⟨r, hr, Finset.image_image.symm⟩
    obtain ⟨d, hd, j, hdj⟩ := exists_disc_dart
      ((W'.exists_target_iff_subset_side (S'.singleton_mem_faces c)).1
        ⟨{x}, S''.singleton_mem_faces x, by simp [hx, b]⟩)
    obtain ⟨d', hd', h₁, -⟩ := W'.exists_side_target
      ((StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d).2 hdj)
    have hd'x : d'.1.1 = x :=
      W'.target_strictMono.injective (h₁.trans ((congrArg W'.source hd).trans hx.symm))
    have hd'j : S''.face d' = Sum.inr j :=
      (StringNet.mem_walk_base_iff S''.toMap S''.base.2 (Sum.inr j) d').1 hd'
    set Z := (fun w => (Pi.single (f (W.target w)) 1 : Fin m'' → ℝ)) ''
      {w | IsCircleNeighbour S' c w}
    have hCarc : Canon.Ends.IsPLCell 0 (standardRealization C).space Z := by
      have := isPLCell_link_of_disc_vertex S' hdj (f := f ∘ W.target) (D := C)
        (hf.comp W.target_strictMono.injective) (by rw [hd]; rfl)
      rwa [hd] at this
    have hDarc : Canon.Ends.IsPLCell 0 (standardRealization D).space Z := by
      have := isPLCell_link_of_disc_vertex S'' hd'j (f := g ∘ W'.target) (D := D)
        (hg.comp W'.target_strictMono.injective) (by rw [hd'x]; rfl)
      rw [hd'x] at this
      convert this using 1
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨w', hw', he⟩ := exists_circleNeighbour_target W' hw hx
        exact ⟨w', hw', by simp [he, h.comp_eq]⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨w', hw', he⟩ := exists_circleNeighbour_source W' hw hx.symm
        exact ⟨w', hw', by simp [← he, h.comp_eq]⟩
    have hCD : (standardRealization C).space ∩ (standardRealization D).space = Z := by
      have hE : (C ⊓ D).faces = (fun w => ({f (W.target w)} : Finset (Fin m''))) ''
          {w | IsCircleNeighbour S' c w} := inter_links_eq h c hx
      rw [← space_standard_inter (C := C ⊓ D) rfl]
      ext p
      simp only [(isBasisRealization_standard _).mem_space_iff, hE, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, -, hsum, hout⟩
        refine ⟨w, hw, funext fun i => ?_⟩
        rw [Finset.sum_singleton] at hsum
        rcases eq_or_ne i (f (W.target w)) with rfl | hi
        · dsimp only
          rw [Pi.single_eq_same, hsum]
        · dsimp only
          rw [Pi.single_eq_of_ne hi, hout i (by simpa using hi)]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, fun i => by
          rcases eq_or_ne i (f (W.target w)) with rfl | hi <;> simp [*],
          by simp, fun i hi => Pi.single_eq_of_ne (by simpa using hi) _⟩
    exact isCombinatorialBall_union hR hCA hA hB hArim hBrim hCarc hDarc hCD
  · left
    have ha : ∀ y, W.source y ≠ a := fun y hy => hb
      ((RelativeComplex.IsComposite.mem_range_source_iff_mem_range_target W W' c).1 ⟨y, hy⟩)
    refine isCombinatorialSphere_union hR hCA hA hB ?_ ?_
    · refine space_boundary_map_link W a hf C fun t => ⟨?_, ?_⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, Or.inr ⟨c, rfl, r, hr, rfl⟩, Finset.image_image⟩
      · rintro ⟨_, ⟨y, hy, -⟩ | ⟨c', hc', r, hr, rfl⟩, rfl⟩
        · exact absurd hy (ha y)
        · obtain rfl := W.target_strictMono.injective hc'
          exact ⟨r, hr, Finset.image_image.symm⟩
    · refine space_boundary_map_link W' b hg C fun t => ⟨?_, ?_⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, Or.inl ⟨c, rfl, r, hr, rfl⟩, by rw [Finset.image_image, hfg]⟩
      · rintro ⟨_, ⟨c', hc', r, hr, rfl⟩ | ⟨x, hx, -⟩, rfl⟩
        · obtain rfl := W'.source_strictMono.injective hc'
          exact ⟨r, hr, by rw [Finset.image_image, hfg]⟩
        · exact absurd ⟨x, hx⟩ hb

include h in
open Classical in
/-- **Two relative complexes glued along their common end form a manifold with boundary.** -/
theorem isCombinatorialManifoldWithBoundary_glued :
    (onFinsupp (𝕜 := ℝ) L'').IsCombinatorialManifoldWithBoundary 3 := by
  have hL := isBasisRealization_standard L''
  have key : (standardRealization L'').IsCombinatorialManifoldWithBoundary 3 := by
    refine ⟨finite_standard L'', fun p hp => ?_⟩
    obtain ⟨z, -, rfl⟩ := hL.exists_single_eq_of_mem_vertices hp
    show ((standardRealization L'').link {Pi.single z 1}).IsCombinatorialSphere 2 ∨ _
    have he : (standardRealization L'').link {Pi.single z 1} =
        standardRealization (L''.link {z}) :=
      SimplicialComplex.ext ((hL.link z).trans (isBasisRealization_standard (L''.link {z})).symm)
    rw [he]
    have hside : ∀ {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {φ : Fin p → Fin m''}
        (_ : Injective φ) (w : Fin p), (L''.link {z}).faces =
          (fun t => t.image φ) '' (A.link {w}).faces →
        (standardRealization (A.link {w})).IsCombinatorialSphere 2 ∨
          (standardRealization (A.link {w})).IsCombinatorialBall 2 →
        (standardRealization (L''.link {z})).IsCombinatorialSphere 2 ∨
          (standardRealization (L''.link {z})).IsCombinatorialBall 2 :=
      fun hφ _ he ho => ho.imp (isCombinatorialSphere_and_ball_image hφ he).1
        (isCombinatorialSphere_and_ball_image hφ he).2
    rcases h.mem_range_vertex z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ Set.range W.target
      · obtain ⟨c, rfl⟩ := hw
        exact link_middle_sphere_or_ball h c
      · exact hside h.strictMono_inl.injective w (link_eq_map_link h hw) (link_sphere_or_ball W w)
    · by_cases hw : w ∈ Set.range W'.source
      · obtain ⟨c, rfl⟩ := hw
        rw [← h.comp_eq]
        exact link_middle_sphere_or_ball h c
      · exact hside h.strictMono_inr.injective w (link_eq_map_link (isPushout_swap h) hw)
          (link_sphere_or_ball W' w)
  convert (hL.isCombinatorialManifoldWithBoundary_iff 3).1 key

end ShortProofs.TuraevViroExtended
