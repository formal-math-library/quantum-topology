/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarStarring
import Canon.Lemmas.StateSum.Graded.Glue

/-!
# Maps of cone cylinders

An order embedding of the bottom, compatible with one of the top, embeds the cone cylinder, and
a simplex of the larger cylinder that lies over the image of a simplex comes from the smaller
one.  The positively ordered tetrahedra follow, and exchanging top and bottom of the cylinder
over the bottom itself reverses the triangles it continues.  Over a pure surface every triangle
of the cylinder with a centre lies in a tetrahedron.

* `PreAbstractSimplicialComplex.CollarVertex.map`: the map of the vertices.
* `PreAbstractSimplicialComplex.IsOrdEmbedding.collarMap`,
  `PreAbstractSimplicialComplex.exists_image_eq_of_mem_collar`: embedding and preimages.
* `PreAbstractSimplicialComplex.map_comp_mem_collarOrderings_iff`,
  `PreAbstractSimplicialComplex.swap_comp_mem_collarOrderings_iff`: the tetrahedra.
* `PreAbstractSimplicialComplex.exists_card_four_of_mem_collar`,
  `PreAbstractSimplicialComplex.exists_ordTetrahedron_of_subset`: purity.
-/

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U U' V V' : Type*} [LinearOrder U] [LinearOrder U'] [LinearOrder V] [LinearOrder V']

namespace CollarVertex

/-- The map of the vertices of cone cylinders given by maps of the bottom and of the top. -/
def map (g : U → U') (f : V → V') : CollarVertex U V → CollarVertex U' V'
  | top v => top (f v)
  | bottom u => bottom (g u)
  | centre σ => centre ⟨σ.1.image g, σ.2.image g⟩

variable {g : U → U'} {f : V → V'}

omit [LinearOrder U] [LinearOrder V] [LinearOrder V'] in
theorem map_injective (hg : Function.Injective g) (hf : Function.Injective f) :
    Function.Injective (map g f) := by
  rintro (v | u | σ) (v' | u' | σ') h <;> simp_all [map, hf.eq_iff, hg.eq_iff]
  exact Subtype.ext (Finset.image_injective hg h)

omit [LinearOrder U] [LinearOrder V] [LinearOrder V'] in
/-- A map of the top after a map of both ends. -/
theorem mapTop_comp_map {V'' : Type*} (e : V' → V'') :
    mapTop e ∘ map g f = map g (e ∘ f) :=
  funext fun a => by cases a <;> rfl

omit [LinearOrder U] [LinearOrder V] in
theorem swap_injective : Function.Injective (swap (U := U)) :=
  Function.LeftInverse.injective swap_swap

theorem top_lt_top {v w : V} : (top v : CollarVertex U V) < top w ↔ v < w := by
  change code (top v : CollarVertex U V) < code (top w) ↔ _
  simp [code]

theorem bottom_lt_bottom {u w : U} : (bottom u : CollarVertex U V) < bottom w ↔ u < w := by
  change code (bottom u : CollarVertex U V) < code (bottom w) ↔ _
  simp [code]

theorem top_lt_bottom (v : V) (u : U) : (top v : CollarVertex U V) < bottom u := by
  change code (top v : CollarVertex U V) < code (bottom u)
  simp [code]

theorem top_lt_centre (v : V) (σ : {σ : Finset U // σ.Nonempty}) :
    (top v : CollarVertex U V) < centre σ := by
  change code (top v : CollarVertex U V) < code (centre σ)
  simp [code]

theorem bottom_lt_centre (u : U) (σ : {σ : Finset U // σ.Nonempty}) :
    (bottom u : CollarVertex U V) < centre σ := by
  change code (bottom u : CollarVertex U V) < code (centre σ)
  simp [code]

theorem centre_lt_centre {σ τ : {σ : Finset U // σ.Nonempty}} :
    (centre σ : CollarVertex U V) < centre τ ↔ toColex σ.1 < toColex τ.1 := by
  change code (centre σ : CollarVertex U V) < code (centre τ) ↔ _
  simp [code]

/-- The foot of the exchanged vertex is the same. -/
theorem foot_swap (a : CollarVertex U U) : a.swap.foot = a.foot := by cases a <;> rfl

end CollarVertex

variable {L : PreAbstractSimplicialComplex U} {L' : PreAbstractSimplicialComplex U'}
  {A : Set (Finset V)} {A' : Set (Finset V')} {ι : U → V} {ι' : U' → V'} {g : U → U'}
  {f : V → V'}

omit [LinearOrder U] in
/-- A simplex of a cone cylinder over singleton carriers lies in or over one simplex of the
bottom. -/
theorem exists_subset_of_mem_collar {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collar L A singleton ι).faces) :
    ∃ σ ∈ L.faces, bottomPart t ⊆ σ ∧ topPart t ⊆ σ.image ι ∧ ∀ τ ∈ centrePart t, τ.1 ⊆ σ := by
  obtain ⟨⟨a, ha⟩, hC, hB, hT, hle, -⟩ := ht
  simp only [Finset.biUnion_singleton_eq_self] at hT hle
  by_cases hc : (centrePart t).Nonempty
  · obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image (centrePart t) (fun τ => τ.1.card) hc
    refine ⟨σ.1, (hC σ hσ).1, (hle σ hσ).1, (hle σ hσ).2, fun τ hτ => ?_⟩
    rcases (hC σ hσ).2 τ hτ with h | h
    · exact (Finset.eq_of_subset_of_card_le h (hmax τ hτ)).ge
    · exact h
  · rw [Finset.not_nonempty_iff_eq_empty] at hc
    rcases hB with hb | ⟨htop, hb⟩
    · have hne : topPart t ≠ ∅ := fun htop => by
        rcases a with v | u | σ
        · exact Finset.notMem_empty v (htop ▸ mem_topPart.2 ha)
        · exact Finset.notMem_empty u (hb ▸ mem_bottomPart.2 ha)
        · exact Finset.notMem_empty σ (hc ▸ mem_centrePart.2 ha)
      obtain ⟨-, σ, hσ, hsub⟩ := hT.resolve_left hne
      exact ⟨σ, hσ, by simp [hb], hsub, by simp [hc]⟩
    · exact ⟨_, hb, subset_rfl, by simp [htop], by simp [hc]⟩

omit [LinearOrder U] [LinearOrder V] [LinearOrder V'] in
theorem image_map_parts [DecidableEq V] [DecidableEq V'] (t : Finset (CollarVertex U V)) :
    bottomPart (t.image (CollarVertex.map g f)) = (bottomPart t).image g ∧
      topPart (t.image (CollarVertex.map g f)) = (topPart t).image f ∧
      ∀ τ, τ ∈ centrePart (t.image (CollarVertex.map g f)) ↔
        ∃ σ ∈ centrePart t, τ.1 = σ.1.image g := by
  refine ⟨Finset.ext fun x => ?_, Finset.ext fun x => ?_, fun τ => ?_⟩
  · simp only [mem_bottomPart, Finset.mem_image]
    exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.map]; exact ⟨_, hy, he⟩,
      fun ⟨u, hu, he⟩ => ⟨_, hu, by simp [CollarVertex.map, he]⟩⟩
  · simp only [mem_topPart, Finset.mem_image]
    exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.map]; exact ⟨_, hy, he⟩,
      fun ⟨u, hu, he⟩ => ⟨_, hu, by simp [CollarVertex.map, he]⟩⟩
  · simp only [mem_centrePart, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, he⟩
      cases y with
      | top v => simp [CollarVertex.map] at he
      | bottom u => simp [CollarVertex.map] at he
      | centre σ => exact ⟨σ, hy, (congrArg Subtype.val (centre.inj he)).symm⟩
    · rintro ⟨σ, hσ, he⟩
      exact ⟨_, hσ, congrArg centre (Subtype.ext he.symm)⟩

omit [LinearOrder U] in
/-- The image of a simplex of a cone cylinder. -/
theorem image_map_mem_collar (hgL : ∀ s ∈ L.faces, s.image g ∈ L'.faces)
    (hA : ∀ s ∈ A, s.image f ∈ A') (hι : ∀ u, f (ι u) = ι' (g u))
    {t : Finset (CollarVertex U V)} (ht : t ∈ (collar L A singleton ι).faces) :
    t.image (CollarVertex.map g f) ∈ (collar L' A' singleton ι').faces := by
  obtain ⟨hne, hC, hB, hT, hle, hAdown⟩ := ht
  obtain ⟨pb, pt, pc⟩ := image_map_parts (g := g) (f := f) t
  simp only [Finset.biUnion_singleton_eq_self] at hT hle
  have himg : ∀ σ : Finset U, (σ.image ι).image f = (σ.image g).image ι' := fun σ => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ => hι u
  refine ⟨hne.image _, fun τ hτ => ?_, ?_, ?_, fun τ hτ => ?_, fun s hs hs' => ?_⟩
  · obtain ⟨σ, hσ, e⟩ := (pc τ).1 hτ
    refine ⟨e ▸ hgL _ (hC σ hσ).1, fun τ' hτ' => ?_⟩
    obtain ⟨σ', hσ', e'⟩ := (pc τ').1 hτ'
    rw [e, e']
    exact ((hC σ hσ).2 σ' hσ').imp (Finset.image_subset_image (f := g))
      (Finset.image_subset_image (f := g))
  · rw [pb, pt]
    exact hB.imp (by simp +contextual) fun h => ⟨by simp [h.1], hgL _ h.2⟩
  · rw [pt]
    refine hT.imp (by simp +contextual) fun ⟨h, σ, hσ, hsub⟩ => ⟨hA _ h, σ.image g, hgL _ hσ, ?_⟩
    rw [Finset.biUnion_singleton_eq_self, ← himg]
    exact Finset.image_subset_image hsub
  · obtain ⟨σ, hσ, e⟩ := (pc τ).1 hτ
    rw [pb, pt, e, Finset.biUnion_singleton_eq_self, ← himg]
    exact ⟨Finset.image_subset_image (hle σ hσ).1, Finset.image_subset_image (hle σ hσ).2⟩
  · rw [pt] at hs
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hs
    exact hA _ (hAdown r hr (Finset.image_nonempty.1 hs'))

/-- **Embedding of cone cylinders.**  An embedding of the bottom, compatible with an injective
map of the top that keeps the order of its edges, embeds the cone cylinder. -/
theorem IsOrdEmbedding.collarMap (hg : IsOrdEmbedding g L L') (hf : Function.Injective f)
    (hA : ∀ s ∈ A, s.image f ∈ A') (hι : ∀ u, f (ι u) = ι' (g u))
    (hlt : ∀ x y, x < y → {x, y} ∈ A → f x < f y) :
    IsOrdEmbedding (CollarVertex.map g f) (collar L A singleton ι)
      (collar L' A' singleton ι') where
  injective := map_injective hg.injective hf
  mem _ hs := image_map_mem_collar hg.mem hA hι hs
  lt x y hxy hm := by
    obtain ⟨-, hC, hB, -, -, hdown⟩ := hm
    rcases x with v | u | σ <;> rcases y with v' | u' | σ'
    · exact top_lt_top.2 (hlt v v' (top_lt_top.1 hxy) (hdown _
        (fun z hz => mem_topPart.2 (by simp at hz ⊢; exact hz)) ⟨v, by simp⟩))
    · exact top_lt_bottom _ _
    · exact top_lt_centre _ _
    · exact absurd hxy (top_lt_bottom _ _).not_gt
    · refine bottom_lt_bottom.2 (hg.lt u u' (bottom_lt_bottom.1 hxy) ?_)
      have hsub : ({u, u'} : Finset U) ⊆
          bottomPart ({bottom u, bottom u'} : Finset (CollarVertex U V)) := fun z hz =>
        mem_bottomPart.2 (by simp at hz ⊢; exact hz)
      refine mem_faces_of_subset ?_ hsub ⟨u, by simp⟩
      exact (hB.resolve_left fun h =>
        Finset.notMem_empty u (h ▸ mem_bottomPart.2 (by simp))).2
    · exact bottom_lt_centre _ _
    · exact absurd hxy (top_lt_centre _ _).not_gt
    · exact absurd hxy (bottom_lt_centre _ _).not_gt
    · refine centre_lt_centre.2 ?_
      have hlt' := centre_lt_centre.1 hxy
      rcases (hC σ (mem_centrePart.2 (by simp))).2 σ' (mem_centrePart.2 (by simp)) with h | h
      · refine Finset.Colex.toColex_lt_toColex_of_ssubset
          ((Finset.image_ssubset_image hg.injective).2 ?_)
        exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hlt'.ne (congrArg _ e)⟩
      · exact absurd (Finset.Colex.toColex_le_toColex_of_subset h) hlt'.not_ge

omit [LinearOrder U] in
/-- A simplex of the larger cylinder over the image of a simplex `σ` of the smaller bottom is an
image. -/
theorem exists_image_eq_of_mem_collar (hg : Function.Injective g) (hf : Function.Injective f)
    (hι : ∀ u, f (ι u) = ι' (g u)) {σ : Finset U} (hσ : σ ∈ L.faces)
    (hA : ∀ s ⊆ σ.image ι, s.Nonempty → s ∈ A) {t : Finset (CollarVertex U' V')}
    (ht : t ∈ (collar L' A' singleton ι').faces) (hb : bottomPart t ⊆ σ.image g)
    (htop : topPart t ⊆ (σ.image g).image ι') (hc : ∀ τ ∈ centrePart t, τ.1 ⊆ σ.image g) :
    ∃ s ∈ (collar L A singleton ι).faces, s.image (CollarVertex.map g f) = t := by
  obtain ⟨hne, hC, hB, -, hle, -⟩ := ht
  simp only [Finset.biUnion_singleton_eq_self] at hle
  set s := t.preimage (CollarVertex.map g f) (map_injective hg hf).injOn with hs
  have himg : ∀ τ : Finset U, (τ.image ι).image f = (τ.image g).image ι' := fun τ => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun u _ => hι u
  have hst : s.image (CollarVertex.map g f) = t := by
    refine Finset.ext fun a => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_preimage.1 hb'
    · suffices ∃ b, CollarVertex.map g f b = a by
        obtain ⟨b, rfl⟩ := this
        exact Finset.mem_image_of_mem _ (Finset.mem_preimage.2 h)
      rcases a with v | u | τ
      · have := htop (mem_topPart.2 h)
        rw [← himg] at this
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 this
        exact ⟨top w, rfl⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (hb (mem_bottomPart.2 h))
        exact ⟨bottom w, rfl⟩
      · obtain ⟨r, -, hr⟩ := Finset.subset_image_iff.1 (hc τ (mem_centrePart.2 h))
        exact ⟨centre ⟨r, Finset.image_nonempty.1 (hr ▸ τ.2)⟩,
          congrArg centre (Subtype.ext hr)⟩
  obtain ⟨pb, pt, pc⟩ := image_map_parts (g := g) (f := f) s
  rw [hst] at pb pt pc
  have hsne : s.Nonempty := Finset.image_nonempty.1 (hst ▸ hne)
  have hcs : ∀ τ ∈ centrePart s, (⟨τ.1.image g, τ.2.image g⟩ : {σ : Finset U' // σ.Nonempty}) ∈
      centrePart t := fun τ hτ => (pc _).2 ⟨τ, hτ, rfl⟩
  have hbs : bottomPart s ⊆ σ := (Finset.image_subset_image_iff hg).1 (pb ▸ hb)
  have hts : topPart s ⊆ σ.image ι := (Finset.image_subset_image_iff hf).1
    (by rw [← pt, himg]; exact htop)
  refine ⟨s, ⟨hsne, fun τ hτ => ⟨?_, fun τ' hτ' => ?_⟩, ?_, ?_, fun τ hτ => ?_, ?_⟩, hst⟩
  · exact mem_faces_of_subset hσ ((Finset.image_subset_image_iff hg).1 (hc _ (hcs τ hτ))) τ.2
  · exact ((hC _ (hcs τ hτ)).2 _ (hcs τ' hτ')).imp (Finset.image_subset_image_iff hg).1
      (Finset.image_subset_image_iff hg).1
  · refine (bottomPart s).eq_empty_or_nonempty.imp id fun h => ⟨?_, mem_faces_of_subset hσ hbs h⟩
    rw [← Finset.image_eq_empty (f := f), ← pt]
    exact (hB.resolve_left (by rw [pb]; exact (h.image g).ne_empty)).1
  · refine (topPart s).eq_empty_or_nonempty.imp id fun h => ⟨hA _ hts h, σ, hσ, ?_⟩
    rwa [Finset.biUnion_singleton_eq_self]
  · rw [Finset.biUnion_singleton_eq_self]
    have h := hle _ (hcs τ hτ)
    rw [pb, pt, ← himg] at h
    exact ⟨(Finset.image_subset_image_iff hg).1 h.1, (Finset.image_subset_image_iff hf).1 h.2⟩
  · exact fun r hr => hA r (hr.trans hts)

omit [LinearOrder V] [LinearOrder V'] in
/-- The tetrahedra of a cone cylinder follow an embedding. -/
theorem map_comp_mem_collarOrderings_iff [DecidableEq V] [DecidableEq V']
    (hg : Function.Injective g) (hf : Function.Injective f) (hι : ∀ u, f (ι u) = ι' (g u))
    (pos : Set (Fin 3 → U')) (w : Fin 4 → CollarVertex U V) :
    CollarVertex.map g f ∘ w ∈ collarOrderings ι' pos ↔
      w ∈ collarOrderings ι {r | g ∘ r ∈ pos} := by
  have hinj := (map_injective hg hf).comp_left (α := Fin 4)
  have h3 : ∀ a b c : U, g ∘ ![a, b, c] = ![g a, g b, g c] := fun a b c =>
    funext fun i => by fin_cases i <;> rfl
  have h4 : ∀ (x y z d : CollarVertex U V) (π : Equiv.Perm (Fin 4)),
      CollarVertex.map g f ∘ (![x, y, z, d] ∘ π) = ![CollarVertex.map g f x, CollarVertex.map g f y,
        CollarVertex.map g f z, CollarVertex.map g f d] ∘ π := fun x y z d π =>
    funext fun i => by
      show CollarVertex.map g f (![x, y, z, d] (π i)) = _
      generalize hj : π i = j
      simp only [Function.comp_apply, hj]
      fin_cases j <;> rfl
  constructor
  · rintro ⟨a, b, c, π, hr, hπ, Z, Zab, Za, Zb, hZ, hab, ha, hb, hw⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : {σ : Finset U // σ.Nonempty}, Z.1 = σ.1.image g := by
      have hlast : ∃ x, CollarVertex.map g f x = centre Z := ⟨w (π.symm 3), by
        rcases hw with h | h | h | h | h | h | h | h <;>
          simpa using congrFun h (π.symm 3)⟩
      obtain ⟨x, hx⟩ := hlast
      cases x <;> simp [CollarVertex.map] at hx
      exact ⟨_, (congrArg Subtype.val hx).symm⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hσ ▸ hZ ▸ (by simp : a ∈ ({a, b, c} : Finset U')))
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hσ ▸ hZ ▸ (by simp : b ∈ ({g a, b, c} : Finset U')))
    obtain ⟨c, -, rfl⟩ :=
      Finset.mem_image.1 (hσ ▸ hZ ▸ (by simp : c ∈ ({g a, g b, c} : Finset U')))
    let Z₀ : {σ : Finset U // σ.Nonempty} := ⟨{a, b, c}, Finset.insert_nonempty _ _⟩
    let Zab₀ : {σ : Finset U // σ.Nonempty} := ⟨{a, b}, Finset.insert_nonempty _ _⟩
    let Za₀ : {σ : Finset U // σ.Nonempty} := ⟨{a}, Finset.singleton_nonempty _⟩
    let Zb₀ : {σ : Finset U // σ.Nonempty} := ⟨{b}, Finset.singleton_nonempty _⟩
    obtain rfl : Z = ⟨Z₀.1.image g, Z₀.2.image g⟩ := Subtype.ext (by simp [hZ, Z₀])
    obtain rfl : Zab = ⟨Zab₀.1.image g, Zab₀.2.image g⟩ := Subtype.ext (by simp [hab, Zab₀])
    obtain rfl : Za = ⟨Za₀.1.image g, Za₀.2.image g⟩ := Subtype.ext (by simp [ha, Za₀])
    obtain rfl : Zb = ⟨Zb₀.1.image g, Zb₀.2.image g⟩ := Subtype.ext (by simp [hb, Zb₀])
    refine ⟨a, b, c, π, by show g ∘ ![a, b, c] ∈ pos; rw [h3]; exact hr, hπ, Z₀, Zab₀, Za₀, Zb₀,
      rfl, rfl, rfl, rfl, ?_⟩
    simp only [← hι] at hw
    rcases hw with h | h | h | h | h | h | h | h
    exacts [Or.inl (hinj (h.trans (h4 (bottom a) (bottom b) (bottom c) (centre Z₀) π).symm)),
      Or.inr (Or.inl (hinj (h.trans (h4 (bottom b) (bottom a) (centre Zab₀) (centre Z₀) π).symm))),
      Or.inr (Or.inr (Or.inl
        (hinj (h.trans (h4 (bottom a) (centre Za₀) (centre Zab₀) (centre Z₀) π).symm)))),
      Or.inr (Or.inr (Or.inr (Or.inl
        (hinj (h.trans (h4 (centre Zb₀) (bottom b) (centre Zab₀) (centre Z₀) π).symm))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hinj (h.trans (h4 (top (ι b)) (top (ι a)) (top (ι c)) (centre Z₀) π).symm)))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hinj (h.trans (h4 (top (ι a)) (top (ι b)) (centre Zab₀) (centre Z₀) π).symm))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hinj (h.trans (h4 (centre Za₀) (top (ι a)) (centre Zab₀) (centre Z₀) π).symm)))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hinj (h.trans (h4 (top (ι b)) (centre Zb₀) (centre Zab₀) (centre Z₀) π).symm))))))))]
  · rintro ⟨a, b, c, π, hr, hπ, Z, Zab, Za, Zb, hZ, hab, ha, hb, hw⟩
    refine ⟨g a, g b, g c, π, h3 a b c ▸ hr, hπ, ⟨Z.1.image g, Z.2.image g⟩,
      ⟨Zab.1.image g, Zab.2.image g⟩, ⟨Za.1.image g, Za.2.image g⟩, ⟨Zb.1.image g, Zb.2.image g⟩,
      by simp [hZ], by simp [hab], by simp [ha], by simp [hb], ?_⟩
    simp only [← hι]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [h4]
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]

/-- Exchanging top and bottom embeds the cone cylinder over the bottom itself in itself. -/
theorem isOrdEmbedding_swap :
    IsOrdEmbedding swap (collar L L.faces singleton id) (collar L L.faces singleton id) where
  injective := swap_injective
  mem t ht := by
    obtain ⟨hne, hC, hB, hT, hle, -⟩ := ht
    have pb : bottomPart (t.image swap) = topPart t := Finset.ext fun x => by
      simp only [mem_bottomPart, mem_topPart, Finset.mem_image]
      exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.swap],
        fun h => ⟨_, h, rfl⟩⟩
    have pt : topPart (t.image swap) = bottomPart t := Finset.ext fun x => by
      simp only [mem_bottomPart, mem_topPart, Finset.mem_image]
      exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.swap],
        fun h => ⟨_, h, rfl⟩⟩
    have pc : centrePart (t.image swap) = centrePart t := Finset.ext fun x => by
      simp only [mem_centrePart, Finset.mem_image]
      exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.swap],
        fun h => ⟨_, h, rfl⟩⟩
    simp only [Finset.biUnion_singleton_eq_self, Finset.image_id] at hT hle
    refine ⟨hne.image _, pc ▸ hC, ?_, ?_, fun σ hσ => ?_, fun s hs hs' => ?_⟩
    · rw [pb, pt]
      rcases hT with h | ⟨h, -⟩
      · exact Or.inl h
      · rcases hB with hb | ⟨ht', -⟩
        · exact Or.inr ⟨hb, h⟩
        · exact Or.inl ht'
    · rw [pt, Finset.biUnion_singleton_eq_self]
      exact hB.imp id fun h => ⟨h.2, _, h.2, by simp⟩
    · rw [pb, pt, Finset.biUnion_singleton_eq_self, Finset.image_id]
      exact (hle σ (pc ▸ hσ)).symm
    · rw [pt] at hs
      exact mem_faces_of_subset
        ((hB.resolve_left ((hs'.mono hs).ne_empty)).2) hs hs'
  lt x y hxy hm := by
    obtain ⟨-, -, hB, -, -, -⟩ := hm
    rcases x with v | u | σ <;> rcases y with v' | u' | σ'
    · exact bottom_lt_bottom.2 (top_lt_top.1 hxy)
    · refine absurd ((hB.resolve_left fun h => ?_).1) fun h => ?_
      · exact Finset.notMem_empty u' (h ▸ mem_bottomPart.2 (by simp))
      · exact Finset.notMem_empty v (h ▸ mem_topPart.2 (by simp))
    · exact bottom_lt_centre _ _
    · exact absurd hxy (top_lt_bottom _ _).not_gt
    · exact top_lt_top.2 (bottom_lt_bottom.1 hxy)
    · exact top_lt_centre _ _
    · exact absurd hxy (top_lt_centre _ _).not_gt
    · exact absurd hxy (bottom_lt_centre _ _).not_gt
    · exact centre_lt_centre.2 (centre_lt_centre.1 hxy)

omit [LinearOrder U] in
/-- Exchanging top and bottom reverses the triangles that the cylinder continues. -/
theorem swap_comp_mem_collarOrderings_iff [DecidableEq U] (pos : Set (Fin 3 → U))
    (w : Fin 4 → CollarVertex U U) :
    swap ∘ w ∈ collarOrderings id pos ↔
      w ∈ collarOrderings id {r | r ∘ Equiv.swap 0 1 ∈ pos} := by
  have h4 : ∀ (x y z d : CollarVertex U U) (π : Equiv.Perm (Fin 4)),
      swap ∘ (![x, y, z, d] ∘ π) = ![x.swap, y.swap, z.swap, d.swap] ∘ π := fun x y z d π =>
    funext fun i => by
      show CollarVertex.swap (![x, y, z, d] (π i)) = _
      generalize hj : π i = j
      simp only [Function.comp_apply, hj]
      fin_cases j <;> rfl
  have h3 : ∀ a b c : U, ![a, b, c] ∘ Equiv.swap 0 1 = ![b, a, c] := fun a b c =>
    funext fun i => by fin_cases i <;> rfl
  have key : ∀ (P : Set (Fin 3 → U)) v, v ∈ collarOrderings id P →
      swap ∘ v ∈ collarOrderings id {r | r ∘ Equiv.swap 0 1 ∈ P} := by
    rintro P v ⟨a, b, c, π, hr, hπ, Z, Zab, Za, Zb, hZ, hab, ha, hb, hv⟩
    refine ⟨b, a, c, π, ?_, hπ, Z, Zab, Zb, Za, ?_, ?_, hb, ha, ?_⟩
    · show ![b, a, c] ∘ Equiv.swap 0 1 ∈ P
      rwa [h3]
    · rw [hZ, Finset.insert_comm]
    · rw [hab, Finset.pair_comm]
    · rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [h4, CollarVertex.swap, id_eq, true_or, or_true]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [← Function.comp_assoc, show swap ∘ swap (U := U) = id from funext swap_swap] using
      key pos _ h
  · have h' := key _ _ h
    simpa [Function.comp_assoc, ← Equiv.coe_trans] using h'

/-- Over a pure surface a triangle of the cone cylinder with a centre lies in a tetrahedron. -/
theorem exists_card_four_of_mem_collar
    (hL : ∀ s ∈ L.faces, ∃ Z ∈ L.faces, s ⊆ Z ∧ Z.card = 3) {t : Finset (CollarVertex U U)}
    (ht : t ∈ (collar L L.faces singleton id).faces) (hcard : t.card = 3)
    (hc : (centrePart t).Nonempty) :
    ∃ r ∈ (collar L L.faces singleton id).faces, r.card = 4 ∧ t ⊆ r := by
  obtain ⟨hne, hC, hB, hT, hle, -⟩ := ht
  simp only [Finset.biUnion_singleton_eq_self, Finset.image_id] at hT hle
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image (centrePart t) (fun τ => τ.1.card) hc
  obtain ⟨τ₀, hτ₀, hmin⟩ := Finset.exists_min_image (centrePart t) (fun τ => τ.1.card) hc
  have hsub : ∀ τ ∈ centrePart t, τ₀.1 ⊆ τ.1 ∧ τ.1 ⊆ σ.1 := fun τ hτ =>
    ⟨((hC τ₀ hτ₀).2 τ hτ).elim id fun h => (Finset.eq_of_subset_of_card_le h (hmin τ hτ)).ge,
      ((hC σ hσ).2 τ hτ).elim (fun h => (Finset.eq_of_subset_of_card_le h (hmax τ hτ)).ge) id⟩
  obtain ⟨Z, hZ, hσZ, hZ3⟩ := hL σ.1 (hC σ hσ).1
  -- adding one vertex that keeps the conditions
  have key : ∀ (x : CollarVertex U U), x ∉ t →
      (∀ τ ∈ centrePart (insert x t), τ.1 ⊆ Z ∧ (∀ τ' ∈ centrePart (insert x t),
        τ.1 ⊆ τ'.1 ∨ τ'.1 ⊆ τ.1) ∧ bottomPart (insert x t) ⊆ τ.1 ∧
          topPart (insert x t) ⊆ τ.1) →
      (bottomPart (insert x t) = ∅ ∨ topPart (insert x t) = ∅) →
      ∃ r ∈ (collar L L.faces singleton id).faces, r.card = 4 ∧ t ⊆ r := by
    intro x hx hcond hbt
    have hτ₀' : τ₀ ∈ centrePart (insert x t) :=
      mem_centrePart.2 (Finset.mem_insert_of_mem (mem_centrePart.1 hτ₀))
    have hbZ : bottomPart (insert x t) ⊆ Z :=
      (hcond _ hτ₀').2.2.1.trans (hcond _ hτ₀').1
    have htZ : topPart (insert x t) ⊆ Z := (hcond _ hτ₀').2.2.2.trans (hcond _ hτ₀').1
    refine ⟨insert x t, ⟨Finset.insert_nonempty _ _, fun τ hτ => ⟨mem_faces_of_subset hZ
      (hcond τ hτ).1 τ.2, (hcond τ hτ).2.1⟩, ?_, ?_, fun τ hτ => ?_, fun s hs hs' => ?_⟩,
      by rw [Finset.card_insert_of_notMem hx, hcard], Finset.subset_insert _ _⟩
    · exact (bottomPart (insert x t)).eq_empty_or_nonempty.imp id fun h =>
        ⟨hbt.resolve_left h.ne_empty, mem_faces_of_subset hZ hbZ h⟩
    · refine (topPart (insert x t)).eq_empty_or_nonempty.imp id fun h =>
        ⟨mem_faces_of_subset hZ htZ h, Z, hZ, ?_⟩
      rwa [Finset.biUnion_singleton_eq_self, Finset.image_id]
    · rw [Finset.biUnion_singleton_eq_self, Finset.image_id]
      exact (hcond τ hτ).2.2
    · exact mem_faces_of_subset hZ (hs.trans htZ) hs'
  have hbt : bottomPart t = ∅ ∨ topPart t = ∅ := hB.imp id And.left
  have hparts : ∀ c : {σ : Finset U // σ.Nonempty},
      bottomPart (insert (centre c) t) = bottomPart t ∧ topPart (insert (centre c) t) = topPart t :=
    fun c => ⟨Finset.ext fun z => by simp, Finset.ext fun z => by simp⟩
  by_cases hσ3 : σ.1 = Z
  swap
  · -- the centre of a triangle above the chain
    have hxC : (⟨Z, Finset.card_pos.1 (by omega)⟩ : {σ : Finset U // σ.Nonempty}) ∉ centrePart t :=
      fun h => hσ3 (Finset.Subset.antisymm hσZ (hsub _ h).2)
    refine key (centre ⟨Z, Finset.card_pos.1 (by omega)⟩) (fun h => hxC (mem_centrePart.2 h))
      (fun τ hτ => ?_) ?_
    · rw [mem_centrePart, Finset.mem_insert] at hτ
      rw [(hparts _).1, (hparts _).2]
      rcases hτ with hτ | hτ
      · obtain rfl := centre.inj hτ
        refine ⟨subset_rfl, fun τ' hτ' => ?_, (hle σ hσ).1.trans hσZ, (hle σ hσ).2.trans hσZ⟩
        rcases Finset.mem_insert.1 (mem_centrePart.1 hτ') with h | h
        · exact Or.inl (centre.inj h ▸ subset_rfl)
        · exact Or.inr ((hsub τ' (mem_centrePart.2 h)).2.trans hσZ)
      · have hτ' := mem_centrePart.2 hτ
        refine ⟨(hsub τ hτ').2.trans hσZ, fun τ' hτ'' => ?_, hle τ hτ'⟩
        rcases Finset.mem_insert.1 (mem_centrePart.1 hτ'') with h | h
        · exact Or.inl (centre.inj h ▸ (hsub τ hτ').2.trans hσZ)
        · exact (hC τ hτ').2 τ' (mem_centrePart.2 h)
    · rwa [(hparts _).1, (hparts _).2]
  · have hcases : bottomPart t ⊂ τ₀.1 ∧ topPart t = ∅ ∨ topPart t ⊂ τ₀.1 ∧ bottomPart t = ∅ ∨
        bottomPart t = τ₀.1 ∧ topPart t = ∅ ∨ topPart t = τ₀.1 ∧ bottomPart t = ∅ := by
      rcases hbt with h | h
      · by_cases he : topPart t = τ₀.1
        · exact Or.inr (Or.inr (Or.inr ⟨he, h⟩))
        · exact Or.inr (Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨(hle τ₀ hτ₀).2, he⟩, h⟩)
      · by_cases he : bottomPart t = τ₀.1
        · exact Or.inr (Or.inr (Or.inl ⟨he, h⟩))
        · exact Or.inl ⟨Finset.ssubset_iff_subset_ne.2 ⟨(hle τ₀ hτ₀).1, he⟩, h⟩
    have hgap : bottomPart t = τ₀.1 ∨ topPart t = τ₀.1 →
        ∃ r ∈ (collar L L.faces singleton id).faces, r.card = 4 ∧ t ⊆ r := by
      intro hfull
      have h1 : τ₀.1.card = 1 ∧ centrePart t ⊆ {τ₀, σ} ∧ τ₀ ≠ σ := by
        have hcnt : τ₀.1.card + (centrePart t).card = 3 := by
          have hdisj : t = (bottomPart t).image bottom ∪ (topPart t).image top ∪
              (centrePart t).image centre := Finset.ext fun z => by cases z <;> simp
          have := congrArg Finset.card hdisj
          rw [hcard, Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_left]; rintro (v | u | τ) hz hz' <;> simp at hz hz'),
            Finset.card_union_of_disjoint (by
              rw [Finset.disjoint_left]; rintro (v | u | τ) hz hz' <;> simp at hz hz'),
            Finset.card_image_of_injective _ bottom_injective,
            Finset.card_image_of_injective _ top_injective,
            Finset.card_image_of_injective _ centre_injective] at this
          rcases hfull with h | h
          · rw [(hbt.resolve_left fun h' => τ₀.2.ne_empty (h ▸ h')), h] at this
            simpa using this.symm
          · rw [(hbt.resolve_right fun h' => τ₀.2.ne_empty (h ▸ h')), h] at this
            simpa using this.symm
        have hne : τ₀ ≠ σ := fun e => by
          have h3' : τ₀.1.card = 3 := by rw [e, hσ3, hZ3]
          have := hc.card_pos
          omega
        have h2 : 2 ≤ (centrePart t).card := by
          rw [← Finset.card_pair hne]
          exact Finset.card_le_card (Finset.insert_subset hτ₀ (Finset.singleton_subset_iff.2 hσ))
        have := τ₀.2.card_pos
        refine ⟨by omega, (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hτ₀ (Finset.singleton_subset_iff.2 hσ)) ?_).ge, hne⟩
        rw [Finset.card_pair hne]
        omega
      obtain ⟨h1, hC2, hne⟩ := h1
      obtain ⟨z, hzσ, hz⟩ := Finset.not_subset.1
        (fun h : σ.1 ⊆ τ₀.1 => by have := Finset.card_le_card h; rw [hσ3, hZ3] at this; omega)
      have hi1 : τ₀.1 ⊆ insert z τ₀.1 := Finset.subset_insert _ _
      have hi2 : insert z τ₀.1 ⊆ σ.1 := Finset.insert_subset hzσ (hsub σ hσ).1
      let m : {σ : Finset U // σ.Nonempty} := ⟨insert z τ₀.1, Finset.insert_nonempty _ _⟩
      have hm : m ∉ centrePart t := fun h => by
        rcases Finset.mem_insert.1 (hC2 h) with h' | h'
        · exact hz (congrArg Subtype.val h' ▸ Finset.mem_insert_self _ _)
        · have h'' := congrArg (fun τ => τ.1.card) (Finset.mem_singleton.1 h')
          simp only [m, Finset.card_insert_of_notMem hz, h1, hσ3, hZ3] at h''
          omega
      refine key (centre m) (fun h => hm (mem_centrePart.2 h)) (fun τ hτ => ?_) ?_
      · rw [(hparts _).1, (hparts _).2]
        have hall : ∀ τ' ∈ centrePart (insert (centre m) t), τ' = τ₀ ∨ τ' = m ∨ τ' = σ := by
          intro τ' hτ'
          rcases Finset.mem_insert.1 (mem_centrePart.1 hτ') with h | h
          · exact Or.inr (Or.inl (centre.inj h))
          · rcases Finset.mem_insert.1 (hC2 (mem_centrePart.2 h)) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
        refine ⟨?_, fun τ' hτ' => ?_, ?_⟩
        · rcases hall τ hτ with rfl | rfl | rfl
          exacts [(hi1.trans hi2).trans hσZ, hi2.trans hσZ, hσZ]
        · rcases hall τ hτ with rfl | rfl | rfl <;> rcases hall τ' hτ' with rfl | rfl | rfl
          exacts [Or.inl subset_rfl, Or.inl hi1, Or.inl (hi1.trans hi2), Or.inr hi1,
            Or.inl subset_rfl, Or.inl hi2, Or.inr (hi1.trans hi2), Or.inr hi2, Or.inl subset_rfl]
        · rcases hall τ hτ with h | h | h <;> rw [h]
          exacts [hle τ₀ hτ₀, ⟨(hle τ₀ hτ₀).1.trans hi1, (hle τ₀ hτ₀).2.trans hi1⟩, hle σ hσ]
      · rwa [(hparts _).1, (hparts _).2]
    rcases hcases with ⟨hlt, htop⟩ | ⟨hlt, hbot⟩ | ⟨he, -⟩ | ⟨he, -⟩
    · obtain ⟨z, hz, hzb⟩ := Finset.exists_of_ssubset hlt
      refine key (bottom z) (fun h => hzb (mem_bottomPart.2 h)) (fun τ hτ => ?_) (Or.inr ?_)
      · have hτ' : τ ∈ centrePart t := by simpa using hτ
        refine ⟨(hsub τ hτ').2.trans hσZ, fun τ' hτ'' => (hC τ hτ').2 τ' (by simpa using hτ''),
          fun y hy => ?_, fun y hy => ?_⟩
        · rcases Finset.mem_insert.1 (mem_bottomPart.1 hy) with h | h
          · exact bottom.inj h ▸ (hsub τ hτ').1 hz
          · exact (hle τ hτ').1 (mem_bottomPart.2 h)
        · exact (hle τ hτ').2 (by simpa using hy)
      · exact Finset.eq_empty_of_forall_notMem fun y hy =>
          Finset.notMem_empty y (htop ▸ mem_topPart.2 (by simpa using hy))
    · obtain ⟨z, hz, hzb⟩ := Finset.exists_of_ssubset hlt
      refine key (top z) (fun h => hzb (mem_topPart.2 h)) (fun τ hτ => ?_) (Or.inl ?_)
      · have hτ' : τ ∈ centrePart t := by simpa using hτ
        refine ⟨(hsub τ hτ').2.trans hσZ, fun τ' hτ'' => (hC τ hτ').2 τ' (by simpa using hτ''),
          fun y hy => ?_, fun y hy => ?_⟩
        · exact (hle τ hτ').1 (by simpa using hy)
        · rcases Finset.mem_insert.1 (mem_topPart.1 hy) with h | h
          · exact top.inj h ▸ (hsub τ hτ').1 hz
          · exact (hle τ hτ').2 (mem_topPart.2 h)
      · exact Finset.eq_empty_of_forall_notMem fun y hy =>
          Finset.notMem_empty y (hbot ▸ mem_bottomPart.2 (by simpa using hy))
    · exact hgap (Or.inl he)
    · exact hgap (Or.inr he)

/-- An ordered triangle in a face with four vertices is a face of an ordered tetrahedron. -/
theorem exists_ordTetrahedron_of_subset {K : PreAbstractSimplicialComplex V} (t : K.OrdTriangle)
    {r : Finset V} (hr : r ∈ K.faces) (h4 : r.card = 4) (htr : {t.1.1, t.1.2.1, t.1.2.2} ⊆ r) :
    ∃ σ : K.OrdTetrahedron, t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3 := by
  set o := r.orderEmbOfFin h4
  have hro : ∀ a, a ∈ r ↔ a = o 0 ∨ a = o 1 ∨ a = o 2 ∨ a = o 3 := fun a => by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin r h4]
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, eq_comm]
    rfl
  have hrs : ({o 0, o 1, o 2, o 3} : Finset _) = r := Finset.ext fun a => by simp [hro]
  refine ⟨⟨(o 0, o 1, o 2, o 3), o.strictMono (by decide), o.strictMono (by decide),
    o.strictMono (by decide), hrs ▸ hr⟩, ?_⟩
  have h1 := t.2.1
  have h2 := t.2.2.1
  rcases (hro _).1 (htr (by simp : t.1.1 ∈ _)) with ha | ha | ha | ha <;>
    rcases (hro _).1 (htr (by simp : t.1.2.1 ∈ _)) with hb | hb | hb | hb <;>
      rcases (hro _).1 (htr (by simp : t.1.2.2 ∈ _)) with hc | hc | hc | hc <;>
        first
        | exact Or.inl (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))
        | exact Or.inr (Or.inl (Subtype.ext (Prod.ext ha (Prod.ext hb hc))))
        | exact Or.inr (Or.inr (Or.inl (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))))
        | exact Or.inr (Or.inr (Or.inr (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))))
        | (rw [ha, hb, o.lt_iff_lt] at h1; exact absurd h1 (by decide))
        | (rw [hb, hc, o.lt_iff_lt] at h2; exact absurd h2 (by decide))

end PreAbstractSimplicialComplex
