import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.Flip

/-!
# Renaming the vertices by a map that is injective on them

The image `K.map f` of a complex under a map `f` of the vertex type that is injective on the
vertices of `K` is a copy of `K`.  Links, circles, pairs of points, singular manifolds and
orientations are carried over (`IsSingularManifold.map_of_injOn`, `IsOrientation.map_of_injOn`),
and `K` is a singular manifold as soon as `K.map f` is one (`IsSingularManifold.of_map`).
-/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K L : PreAbstractSimplicialComplex V}

omit [DecidableEq V] in
/-- The points of a face are vertices. -/
theorem subset_vertices_of_mem {t : Finset V} (ht : t ∈ K.faces) : (t : Set V) ⊆ K.vertices :=
  fun _ hx => mem_of_subset ht (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _)

omit [DecidableEq V] in
/-- For a map that is injective on a set `A`, finite subsets of `A` are contained in each other
as soon as their images are. -/
theorem subset_of_image_subset_image {f : V → W} {A : Set V} (hf : Set.InjOn f A)
    {t u : Finset V} (ht : (t : Set V) ⊆ A) (hu : (u : Set V) ⊆ A)
    (h : t.image f ⊆ u.image f) : t ⊆ u := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hx))
  rwa [← hf (hu hy) (ht hx) hxy]

omit [DecidableEq V] in
/-- Under a renaming that is injective on the vertices, a set of vertices is a face exactly when
its image is a face of the image. -/
theorem image_mem_faces_map_of_injOn {f : V → W} (hf : Set.InjOn f K.vertices) {t : Finset V}
    (ht : (t : Set V) ⊆ K.vertices) : t.image f ∈ (K.map f).faces ↔ t ∈ K.faces := by
  rw [mem_faces_map]
  constructor
  · rintro ⟨t', ht', h⟩
    have h1 := subset_of_image_subset_image hf (subset_vertices_of_mem ht') ht h.subset
    have h2 := subset_of_image_subset_image hf ht (subset_vertices_of_mem ht') h.symm.subset
    rwa [← Finset.Subset.antisymm h1 h2]
  · exact fun h => ⟨t, h, rfl⟩

/-- A renaming that is injective on the vertices carries the link of a face to the link of its
image. -/
theorem link_map_of_injOn {f : V → W} (hf : Set.InjOn f K.vertices) {s : Finset V}
    (hs : s ∈ K.faces) : (K.map f).link (s.image f) = (K.link s).map f := by
  have hsv := subset_vertices_of_mem hs
  ext t
  rw [mem_faces_link, mem_faces_map]
  constructor
  · rintro ⟨hne, hdisj, u, hu, hut⟩
    have huv := subset_vertices_of_mem hu
    have htu : t ⊆ u.image f := by
      rw [hut]
      exact Finset.subset_union_left
    obtain ⟨t', ht'u, rfl⟩ := Finset.subset_image_iff.mp htu
    have ht'v : (t' : Set V) ⊆ K.vertices := fun x hx => huv (ht'u hx)
    refine ⟨t', ⟨Finset.image_nonempty.mp hne, ?_, ?_⟩, rfl⟩
    · rw [Finset.disjoint_left] at hdisj ⊢
      exact fun x hx hxs => hdisj (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hxs)
    · rw [← Finset.image_union] at hut
      have hunion : ((t' ∪ s : Finset V) : Set V) ⊆ K.vertices := by
        intro x hx
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
        · exact ht'v h
        · exact hsv h
      have h1 := subset_of_image_subset_image hf huv hunion hut.subset
      have h2 := subset_of_image_subset_image hf hunion huv hut.symm.subset
      rwa [← Finset.Subset.antisymm h1 h2]
  · rintro ⟨t', ⟨hne, hdisj, hf'⟩, rfl⟩
    have hv := subset_vertices_of_mem hf'
    refine ⟨hne.image f, ?_, ?_⟩
    · rw [Finset.disjoint_left] at hdisj ⊢
      intro y hy hys
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x', hx', hxx⟩ := Finset.mem_image.1 hys
      have : x' = x := hf (hv (Finset.mem_union_right _ hx')) (hv (Finset.mem_union_left _ hx)) hxx
      exact hdisj hx (this ▸ hx')
    · rw [← Finset.image_union]
      exact ⟨_, hf', rfl⟩

/-- The vertices of a link are vertices of the complex. -/
theorem vertices_link_subset (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    (K.link s).vertices ⊆ K.vertices := by
  intro v hv
  have h := (mem_vertices_link.1 hv).2
  exact subset_vertices_of_mem h (Finset.mem_coe.2 (Finset.mem_insert_self v s))

/-- A renaming that is injective on the vertices of a circle gives a circle. -/
theorem IsCircle.map_of_injOn (h : L.IsCircle) {f : V → W} (hf : Set.InjOn f L.vertices) :
    (L.map f).IsCircle := by
  obtain ⟨n, c, hn, hc, h⟩ := h
  have hcv : ∀ i, c i ∈ L.vertices := fun i => by
    change {c i} ∈ L.faces
    rw [h]
    exact ⟨i, Or.inl rfl⟩
  refine ⟨n, f ∘ c, hn, fun i j hij => hc (hf (hcv i) (hcv j) hij), ?_⟩
  ext t
  rw [mem_faces_map, h]
  constructor
  · rintro ⟨t', ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (Finset.image_singleton f _)⟩
    · exact ⟨i, Or.inr (by rw [Finset.image_insert, Finset.image_singleton]; rfl)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨{c i}, ⟨i, Or.inl rfl⟩, Finset.image_singleton f _⟩
    · exact ⟨{c i, c (i + 1)}, ⟨i, Or.inr rfl⟩,
        by rw [Finset.image_insert, Finset.image_singleton]; rfl⟩

omit [DecidableEq V] in
/-- A renaming that is injective on two points gives two points. -/
theorem IsTwoPoints.map_of_injOn (h : L.IsTwoPoints) {f : V → W}
    (hf : Set.InjOn f L.vertices) : (L.map f).IsTwoPoints := by
  obtain ⟨a, b, hab, h⟩ := h
  have hav : a ∈ L.vertices := by
    change {a} ∈ L.faces
    rw [h]
    exact Or.inl rfl
  have hbv : b ∈ L.vertices := by
    change {b} ∈ L.faces
    rw [h]
    exact Or.inr rfl
  refine ⟨f a, f b, fun hfab => hab (hf hav hbv hfab), ?_⟩
  ext t
  rw [mem_faces_map, h]
  constructor
  · rintro ⟨t', rfl | rfl, rfl⟩
    · exact Or.inl (Finset.image_singleton f a)
    · exact Or.inr (Finset.image_singleton f b)
  · rintro (rfl | rfl)
    · exact ⟨{a}, Or.inl rfl, Finset.image_singleton f a⟩
    · exact ⟨{b}, Or.inr rfl, Finset.image_singleton f b⟩

/-- A renaming of the vertices of a singular manifold that is injective on them gives a singular
manifold. -/
theorem IsSingularManifold.map_of_injOn (h : K.IsSingularManifold) {f : V → W}
    (hf : Set.InjOn f K.vertices) : (K.map f).IsSingularManifold := by
  obtain ⟨hfin, hcard, hedge, htri⟩ := h
  refine ⟨hfin.image _, ?_, ?_, ?_⟩
  · rintro s ⟨s', hs', rfl⟩
    exact Finset.card_image_le.trans (hcard s' hs')
  · rintro s ⟨s', hs', rfl⟩ h2
    rw [Finset.card_image_of_injOn (hf.mono (subset_vertices_of_mem hs'))] at h2
    rw [link_map_of_injOn hf hs']
    exact (hedge s' hs' h2).map_of_injOn (hf.mono (vertices_link_subset K s'))
  · rintro s ⟨s', hs', rfl⟩ h3
    rw [Finset.card_image_of_injOn (hf.mono (subset_vertices_of_mem hs'))] at h3
    rw [link_map_of_injOn hf hs']
    exact (htri s' hs' h3).map_of_injOn (hf.mono (vertices_link_subset K s'))

omit [DecidableEq V] in
/-- The vertices of the image of a complex under a renaming are the images of the vertices. -/
theorem vertices_map_subset (K : PreAbstractSimplicialComplex V) (f : V → W) :
    (K.map f).vertices ⊆ f '' K.vertices := by
  rintro w ⟨t, ht, htw⟩
  replace htw : t.image f = {w} := htw
  have hw : w ∈ t.image f := by
    rw [htw]
    exact Finset.mem_singleton_self w
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
  exact ⟨x, subset_vertices_of_mem ht hx, rfl⟩

/-- A complex is a singular manifold as soon as its image under a renaming that is injective on
its vertices is one. -/
theorem IsSingularManifold.of_map {f : V → W} (hf : Set.InjOn f K.vertices)
    (h : (K.map f).IsSingularManifold) : K.IsSingularManifold := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hK : K.faces = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ht
      obtain ⟨x, -⟩ := nonempty_of_mem (K := K) ht
      exact hV.elim x
    refine ⟨by rw [hK]; exact Set.finite_empty, ?_, ?_, ?_⟩ <;>
      · intro s hs
        rw [hK] at hs
        exact absurd hs (Set.notMem_empty s)
  · have hg : Set.LeftInvOn (Function.invFunOn f K.vertices) f K.vertices :=
      hf.leftInvOn_invFunOn
    have key : ∀ t ∈ K.faces, t.image (Function.invFunOn f K.vertices ∘ f) = t := by
      intro t ht
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Function.comp_apply, hg (subset_vertices_of_mem ht hx)]
        exact hx
      · exact fun hz => ⟨z, hz, hg (subset_vertices_of_mem ht hz)⟩
    have hmap : (K.map f).map (Function.invFunOn f K.vertices) = K := by
      ext t
      rw [mem_faces_map]
      constructor
      · rintro ⟨u, ⟨t', ht', rfl⟩, rfl⟩
        rw [Finset.image_image, key t' ht']
        exact ht'
      · intro ht
        refine ⟨t.image f, ⟨t, ht, rfl⟩, ?_⟩
        rw [Finset.image_image, key t ht]
    have hginj : Set.InjOn (Function.invFunOn f K.vertices) (K.map f).vertices := by
      intro w hw w' hw' hww
      obtain ⟨x, hx, rfl⟩ := vertices_map_subset K f hw
      obtain ⟨x', hx', rfl⟩ := vertices_map_subset K f hw'
      rw [hg hx, hg hx'] at hww
      rw [hww]
    exact hmap ▸ h.map_of_injOn hginj

/-- A renaming of the vertices that is injective on them carries orientations to
orientations. -/
theorem IsOrientation.map_of_injOn {P : Set (Fin 4 → V)} (h : K.IsOrientation P) {f : V → W}
    (hf : Set.InjOn f K.vertices) : (K.map f).IsOrientation ((fun v => f ∘ v) '' P) := by
  have hvert : ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces → ∀ i, v i ∈ K.vertices :=
    fun v hv i => subset_vertices_of_mem hv
      (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  have hmem : ∀ v : Fin 4 → V, Finset.univ.image v ∈ K.faces →
      (f ∘ v ∈ (fun v => f ∘ v) '' P ↔ v ∈ P) := by
    intro v hv
    constructor
    · rintro ⟨v', hv', e⟩
      have : v' = v := funext fun i =>
        hf (hvert v' (h.1 v' hv').2 i) (hvert v hv i) (congrFun e i)
      exact this ▸ hv'
    · exact fun hv => ⟨v, hv, rfl⟩
  have hlift : ∀ w : Fin 4 → W, Finset.univ.image w ∈ (K.map f).faces →
      ∃ v : Fin 4 → V, f ∘ v = w ∧ Finset.univ.image v ∈ K.faces := by
    rintro w ⟨s, hs, e⟩
    replace e : s.image f = Finset.univ.image w := e
    have hw : ∀ i, ∃ x ∈ s, f x = w i := fun i => by
      have : w i ∈ s.image f := by rw [e]; exact Finset.mem_image_of_mem w (Finset.mem_univ i)
      simpa using this
    choose v hvs hv using hw
    refine ⟨v, funext hv, ?_⟩
    have hsub : Finset.univ.image v ⊆ s := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hvs i
    have himg : (Finset.univ.image v).image f = s.image f := by
      rw [Finset.image_image, e]
      congr 1
      exact funext hv
    have hsv := subset_vertices_of_mem hs
    have h1 := subset_of_image_subset_image hf hsv (fun x hx => hsv (hsub hx)) himg.symm.subset
    rw [Finset.Subset.antisymm hsub h1]
    exact hs
  have himage : ∀ v : Fin 4 → V, Finset.univ.image (f ∘ v) = (Finset.univ.image v).image f :=
    fun v => (Finset.image_image).symm
  refine ⟨?_, ?_, ?_, h.2.2.2.1.image _, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun i j hij => (h.1 v hv).1
      (hf (hvert v (h.1 v hv).2 i) (hvert v (h.1 v hv).2 j) hij), ?_⟩
    rw [himage]
    exact ⟨_, (h.1 v hv).2, rfl⟩
  · intro w hw hwf π
    obtain ⟨v, rfl, hvf⟩ := hlift w hwf
    have hv : Function.Injective v := fun i j hij => hw (by simp [hij])
    rw [Function.comp_assoc, hmem _ (by rw [image_comp_perm]; exact hvf), hmem v hvf]
    exact h.2.1 v hv hvf π
  · intro w w' hw hwf hw' hwf' h0 hoff
    obtain ⟨v, rfl, hvf⟩ := hlift w hwf
    obtain ⟨v', rfl, hvf'⟩ := hlift w' hwf'
    have hv : Function.Injective v := fun i j hij => hw (by simp [hij])
    have hv' : Function.Injective v' := fun i j hij => hw' (by simp [hij])
    rw [hmem v hvf, hmem v' hvf']
    exact h.2.2.1 v v' hv hvf hv' hvf' (fun e => h0 (by simp [e]))
      (fun i hi => hf (hvert v hvf i) (hvert v' hvf' i) (by simpa using hoff i hi))
  · rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (h.2.2.2.2 s hs)

end PreAbstractSimplicialComplex
