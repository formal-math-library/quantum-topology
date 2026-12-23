/-
Stellar moves of three-dimensional complexes with pendant edges as moves of gluings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.StellarRegion
import Canon.Topology.PiecewiseLinear.Bistellar

/-!
# Stellar moves of complexes with pendant edges

In a complex with pendant edges the tetrahedra form a region without ports whose edges have
connected links, and every other face is a triangle, edge or vertex of them or at most an edge.
A junction is a vertex of a tetrahedron on an edge outside the tetrahedra.  A stellar move keeps
this, keeps the junctions up to the name of a vertex, and is a sequence of the four moves of the
gluings that realise the tetrahedra, with the junctions marked.
-/

open Finset

namespace TetrahedralGluing

variable {U : Type} [DecidableEq U]

/-- The names at the ports, of which there are none. -/
def noPorts : Empty → Fin 4 → U :=
  fun b => b.elim

/-- The triangle degree without ports counts tetrahedra. -/
theorem triangleDegree_noPorts (F : Finset (Finset U)) (t : Finset U) :
    triangleDegree F noPorts t = (F.filter (t ⊆ ·)).card := by
  simp [triangleDegree]

/-- The tetrahedra of the complex form a region with connected edge links, and the other faces
are small. -/
structure IsPendantComplex (X : PreAbstractSimplicialComplex U) (F : Finset (Finset U)) :
    Prop where
  /-- The tetrahedra. -/
  mem_iff : ∀ s, s ∈ F ↔ s ∈ X.faces ∧ s.card = 4
  /-- A face has at most four vertices. -/
  card_le : ∀ s ∈ X.faces, s.card ≤ 4
  /-- A triangle is in a tetrahedron. -/
  triangle : ∀ s ∈ X.faces, s.card = 3 → ∃ c ∈ F, s ⊆ c
  /-- Every triangle is in two tetrahedra or none. -/
  isRegion : IsRegion F noPorts
  /-- The links of edges are connected. -/
  edgesConnected : EdgesConnected F

/-- A vertex of a tetrahedron on an edge outside all tetrahedra. -/
def IsJunction (X : PreAbstractSimplicialComplex U) (u : U) : Prop :=
  (∃ s ∈ X.faces, s.card = 4 ∧ u ∈ s) ∧
    ∃ e ∈ X.faces, e.card = 2 ∧ u ∈ e ∧ ∀ s ∈ X.faces, s.card = 4 → ¬e ⊆ s

/-- Realisations of the tetrahedra of the complexes are exchanged by the four moves keeping the
junctions. -/
def JunctionEquivalent (X Y : PreAbstractSimplicialComplex U) : Prop :=
  ∀ (F G : Finset (Finset U)), IsPendantComplex X F → IsPendantComplex Y G →
    ∀ {α β : Type} (P : Patch α Empty) (Q : Patch β Empty) (v : α → Fin 4 → U)
      (v' : β → Fin 4 → U), P.Realises v F noPorts → Q.Realises v' G noPorts →
        P.MarkedEquivalent (fun c => IsJunction X (v c.1 c.2)) Q
          fun c => IsJunction Y (v' c.1 c.2)

/-- Every region is realised. -/
theorem IsRegion.exists_realises {B : Type} [Fintype B] {F : Finset (Finset U)}
    {w : B → Fin 4 → U} (hF : IsRegion F w) :
    ∃ (R : Patch {s // s ∈ F} B) (v : {s // s ∈ F} → Fin 4 → U), R.Realises v F w := by
  choose enum henum using fun s : {s // s ∈ F} =>
    IsRegion.exists_enumeration (hF.card_four s.1 s.2)
  obtain ⟨R, hR⟩ := hF.exists_patch (v := enum) (fun s => (henum s).1)
    (fun s s' e => Subtype.ext (by rw [← (henum s).2, e, (henum s').2]))
    fun s => ⟨fun hs => ⟨⟨s, hs⟩, (henum _).2⟩, fun ⟨s', hs'⟩ => hs' ▸ (henum s').2 ▸ s'.2⟩
  exact ⟨R, enum, hR⟩

/-- The tetrahedra of a complex with pendant edges are determined. -/
theorem IsPendantComplex.unique {X : PreAbstractSimplicialComplex U} {F G : Finset (Finset U)}
    (h : IsPendantComplex X F) (h' : IsPendantComplex X G) : F = G := by
  ext s
  rw [h.mem_iff, h'.mem_iff]

/-- A complex is equivalent to itself. -/
theorem JunctionEquivalent.refl (X : PreAbstractSimplicialComplex U) : JunctionEquivalent X X := by
  intro F G hF hG α β P Q v v' hP hQ
  obtain rfl := hF.unique hG
  exact hP.markedEquivalent hQ _

/-- The equivalence is symmetric. -/
theorem JunctionEquivalent.symm {X Y : PreAbstractSimplicialComplex U}
    (h : JunctionEquivalent X Y) : JunctionEquivalent Y X :=
  fun F G hF hG _ _ P Q v v' hP hQ => (h G F hG hF Q P v' v hQ hP).symm

/-- The equivalence is transitive through complexes with pendant edges. -/
theorem JunctionEquivalent.trans {X Y Z : PreAbstractSimplicialComplex U}
    {G : Finset (Finset U)} (hY : IsPendantComplex Y G) (h : JunctionEquivalent X Y)
    (h' : JunctionEquivalent Y Z) : JunctionEquivalent X Z := by
  intro F H hX hZ α β P Q v v' hP hQ
  obtain ⟨R, w, hR⟩ := hY.isRegion.exists_realises
  exact (h F G hX hY P R v w hP hR).trans (h' G H hY hZ R Q w v' hR hQ)

section Rename

variable {V : Type} [DecidableEq V] {X : PreAbstractSimplicialComplex U} {F : Finset (Finset U)}
  {f : U → V} {g : V → U}

/-- Renaming the vertices keeps complexes with pendant edges and their junctions. -/
theorem IsPendantComplex.map (hX : IsPendantComplex X F)
    (hgf : ∀ s ∈ X.faces, ∀ u ∈ s, g (f u) = u) :
    IsPendantComplex (X.map f) (F.image (·.image f)) ∧
      ∀ s ∈ X.faces, ∀ u ∈ s, IsJunction (X.map f) (f u) ↔ IsJunction X u := by
  have hinj : ∀ {s}, s ∈ X.faces → (s.image f).image g = s := fun {s} hs => by
    rw [image_image]
    exact (image_congr fun u hu => hgf s hs u hu).trans image_id
  have hcard : ∀ {s}, s ∈ X.faces → (s.image f).card = s.card := fun {s} hs =>
    le_antisymm card_image_le ((congrArg card (hinj hs)).ge.trans card_image_le)
  have hsub : ∀ {s t}, s ∈ X.faces → t ∈ X.faces → (s.image f ⊆ t.image f ↔ s ⊆ t) :=
    fun {s t} hs ht => ⟨fun h => by
      rw [← hinj hs, ← hinj ht]
      exact image_subset_image h, image_subset_image⟩
  have hmem : ∀ {s u}, s ∈ X.faces → ∀ {t}, t ∈ X.faces → u ∈ t → (f u ∈ s.image f ↔ u ∈ s) :=
    fun {s u} hs {t} ht hu => ⟨fun h => by
      rw [← hinj hs, ← hgf t ht u hu]
      exact mem_image_of_mem g h, mem_image_of_mem f⟩
  have hF : ∀ s ∈ F, s ∈ X.faces := fun s hs => ((hX.mem_iff s).1 hs).1
  refine ⟨⟨fun s => ?_, ?_, ?_, ⟨?_, fun b => b.elim, fun b => b.elim, ?_⟩, ?_⟩, ?_⟩
  · simp only [mem_image, PreAbstractSimplicialComplex.map, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, hF t ht, rfl⟩, (hcard (hF t ht)).trans ((hX.mem_iff t).1 ht).2⟩
    · rintro ⟨⟨t, ht, rfl⟩, h4⟩
      exact ⟨t, (hX.mem_iff t).2 ⟨ht, (hcard ht).symm.trans h4⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hcard ht).trans_le (hX.card_le t ht)
  · rintro _ ⟨t, ht, rfl⟩ h3
    obtain ⟨c, hc, htc⟩ := hX.triangle t ht ((hcard ht).symm.trans h3)
    exact ⟨_, mem_image_of_mem _ hc, image_subset_image htc⟩
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    exact (hcard (hF t ht)).trans ((hX.mem_iff t).1 ht).2
  · intro t ht
    rw [triangleDegree_noPorts]
    by_cases hnone : ∀ c ∈ F.image (·.image f), ¬t ⊆ c
    · exact .inl (card_eq_zero.2 (filter_eq_empty_iff.2 hnone))
    push Not at hnone
    obtain ⟨_, hc, htc⟩ := hnone
    obtain ⟨c, hcF, rfl⟩ := mem_image.1 hc
    obtain ⟨t₀, ht₀, rfl⟩ := subset_image_iff.1 htc
    have ht₀X : t₀ ∈ X.faces := (X.isRelLowerSet_faces (hF c hcF)).2 ht₀
      (card_pos.1 (by have := card_image_le (f := f) (s := t₀); omega))
    have h := hX.isRegion.degree t₀ ((hcard ht₀X).symm.trans ht)
    rw [triangleDegree_noPorts] at h
    rw [filter_image, card_image_of_injOn fun a ha b hb e => by
      rw [← hinj (hF a (mem_filter.1 ha).1), ← hinj (hF b (mem_filter.1 hb).1)]
      exact congrArg (·.image g) e]
    rwa [filter_congr fun a ha => hsub ht₀X (hF a ha)]
  · intro x y hxy p hp a ha b hb hxa hya hxb hyb hpa
    simp only [mem_image] at ha hb
    obtain ⟨a, haF, rfl⟩ := ha
    obtain ⟨b, hbF, rfl⟩ := hb
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hxa
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.1 hya
    refine hX.edgesConnected x₀ y₀ (fun e => hxy (by rw [e])) (fun c => p (c.image f)) ?_ a haF b hbF
      hx₀ hy₀ ((hmem (hF b hbF) (hF a haF) hx₀).1 hxb) ((hmem (hF b hbF) (hF a haF) hy₀).1 hyb) hpa
    rintro c hc c' hc' hxc hyc hxc' hyc' ⟨u, hux, huy, huc, huc'⟩
    refine hp _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hc') (mem_image_of_mem f hxc)
      (mem_image_of_mem f hyc) (mem_image_of_mem f hxc') (mem_image_of_mem f hyc')
      ⟨f u, fun e => hux ?_, fun e => huy ?_, mem_image_of_mem f huc, mem_image_of_mem f huc'⟩
    all_goals
      have := congrArg g e
      rwa [hgf c (hF c hc) u huc, hgf c (hF c hc) _ ‹_›] at this
  · intro s hs u hu
    simp only [IsJunction, PreAbstractSimplicialComplex.map, Set.mem_image]
    constructor
    · rintro ⟨⟨_, ⟨t, ht, rfl⟩, h4, hut⟩, _, ⟨e, he, rfl⟩, h2, hue, hno⟩
      exact ⟨⟨t, ht, (hcard ht).symm.trans h4, (hmem ht hs hu).1 hut⟩, e, he,
        (hcard he).symm.trans h2, (hmem he hs hu).1 hue, fun c hc hc4 h => hno _ ⟨c, hc, rfl⟩
          ((hcard hc).trans hc4) (image_subset_image h)⟩
    · rintro ⟨⟨t, ht, h4, hut⟩, e, he, h2, hue, hno⟩
      refine ⟨⟨_, ⟨t, ht, rfl⟩, (hcard ht).trans h4, mem_image_of_mem f hut⟩, _, ⟨e, he, rfl⟩,
        (hcard he).trans h2, mem_image_of_mem f hue, ?_⟩
      rintro _ ⟨c, hc, rfl⟩ hc4 h
      exact hno c hc ((hcard hc).symm.trans hc4) ((hsub he hc).1 h)

/-- A realisation with renamed vertices realises the renamed tetrahedra. -/
theorem IsPendantComplex.realises_map (hX : IsPendantComplex X F)
    (hgf : ∀ s ∈ X.faces, ∀ u ∈ s, g (f u) = u) {α : Type} {P : Patch α Empty}
    {v : α → Fin 4 → U} (hP : P.Realises v F noPorts) :
    P.Realises (fun i c => f (v i c)) (F.image (·.image f)) noPorts := by
  obtain ⟨hY, -⟩ := hX.map hgf
  have hmem : ∀ i, univ.image (v i) ∈ X.faces := fun i =>
    ((hX.mem_iff _).1 ((hP.mem_iff _).2 ⟨i, rfl⟩)).1
  have hback : ∀ i, (univ.image fun c => f (v i c)).image g = univ.image (v i) := fun i => by
    rw [image_image]
    exact image_congr fun c _ => hgf _ (hmem i) _ (mem_image_of_mem _ (mem_univ c))
  have hF' : ∀ s, s ∈ F.image (·.image f) ↔ ∃ i, univ.image (fun c => f (v i c)) = s := fun s => by
    simp only [mem_image, hP.mem_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [image_image]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, by rw [image_image]; rfl⟩
  refine ⟨hY.isRegion, ⟨hY.isRegion.isNamed (fun i c d e => ?_) (fun i j e => ?_) hF', ?_⟩, hF'⟩
  · exact hP.isNaming.1.injective i (by
      rw [← hgf _ (hmem i) _ (mem_image_of_mem _ (mem_univ c)), e,
        hgf _ (hmem i) _ (mem_image_of_mem _ (mem_univ d))])
  · exact hP.isNaming.1.eq_of_image_eq i j (by rw [← hback i, e, hback j])
  · rintro (x | b) c hc
    · have h := hP.isNaming.2 (.inl x) c hc
      rcases hp : P.partner (.inl x) with y | b
      · rw [hp] at h
        exact congrArg f h
      · exact b.elim
    · exact b.elim

/-- Renaming the vertices is an equivalence. -/
theorem JunctionEquivalent.map {f g : U → U} (hgf : ∀ s ∈ X.faces, ∀ u ∈ s, g (f u) = u) :
    JunctionEquivalent X (X.map f) := by
  intro F G hX hG α β P Q v v' hP hQ
  obtain ⟨hY, hj⟩ := hX.map hgf
  obtain rfl := hY.unique hG
  have hP' := hX.realises_map hgf hP
  have hfun : (fun c : α × Fin 4 => IsJunction X (v c.1 c.2)) =
      fun c => IsJunction (X.map f) (f (v c.1 c.2)) := funext fun c =>
    propext (hj _ ((hX.mem_iff _).1 ((hP.mem_iff _).2 ⟨c.1, rfl⟩)).1 _
      (mem_image_of_mem _ (mem_univ c.2))).symm
  rw [hfun]
  exact hP'.markedEquivalent hQ _

end Rename

section Star

variable {Y : PreAbstractSimplicialComplex U} {σ : Finset U} {a : U}
  (ha : ∀ t ∈ Y.faces, a ∉ t)
include ha

omit ha in
/-- The faces of a stellar subdivision from those before it. -/
theorem star_faces {t : Finset U} :
    t ∈ (Y.stellarSubdivision σ a).faces ↔
      t ∈ Y.faces ∧ ¬σ ⊆ t ∨ ∃ r, σ ∪ r ∈ Y.faces ∧ ¬σ ⊆ r ∧ t = insert a r := by
  simp only [PreAbstractSimplicialComplex.stellarSubdivision, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_image, and_assoc, eq_comm]

/-- Starring a vertex renames it. -/
theorem stellarSubdivision_singleton {x : U} (hx : σ = {x}) :
    Y.stellarSubdivision σ a = Y.map (Function.update id x a) ∧
      (∀ s ∈ Y.faces, ∀ u ∈ s, Function.update id a x (Function.update id x a u) = u) ∧
      ∀ s ∈ (Y.stellarSubdivision σ a).faces, ∀ u ∈ s,
        Function.update id x a (Function.update id a x u) = u := by
  subst hx
  have him : ∀ s : Finset U, s.image (Function.update id x a) =
      if x ∈ s then insert a (s.erase x) else s := fun s => by
    split
    · next h =>
      ext u
      simp only [mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases e : w = x
        · simp [e]
        · simp [e, hw]
      · rintro (rfl | ⟨hu, hus⟩)
        · exact ⟨x, h, by simp⟩
        · exact ⟨u, hus, by simp [hu]⟩
    · next h =>
      refine (image_congr fun u hu => ?_).trans image_id
      exact Function.update_of_ne (fun e : u = x => h (e ▸ hu)) _ _
  have heq : Y.stellarSubdivision {x} a = Y.map (Function.update id x a) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
    rw [star_faces]
    simp only [PreAbstractSimplicialComplex.map, Set.mem_image, singleton_subset_iff, him]
    constructor
    · rintro (⟨ht, hxt⟩ | ⟨r, hr, hxr, rfl⟩)
      · exact ⟨t, ht, if_neg hxt⟩
      · refine ⟨{x} ∪ r, hr, ?_⟩
        rw [if_pos (by simp), singleton_union, erase_insert hxr]
    · rintro ⟨s, hs, rfl⟩
      by_cases hxs : x ∈ s
      · refine .inr ⟨s.erase x, ?_, by simp, if_pos hxs⟩
        rwa [singleton_union, insert_erase hxs]
      · rw [if_neg hxs]
        exact .inl ⟨hs, hxs⟩
  have hfirst : ∀ s ∈ Y.faces, ∀ u ∈ s,
      Function.update id a x (Function.update id x a u) = u := fun s hs u hu => by
    by_cases e : u = x
    · simp [e]
    · rw [Function.update_of_ne (a := u) e, id,
        Function.update_of_ne (fun e' : u = a => ha s hs (e' ▸ hu)), id]
  refine ⟨heq, hfirst, ?_⟩
  rw [heq]
  rintro _ ⟨s, hs, rfl⟩ u hu
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
  rw [hfirst s hs w hw]

variable (hσ2 : 2 ≤ σ.card)
include hσ2

omit ha hσ2 in
/-- The children of a face around the starred simplex. -/
theorem insert_erase_mem_star {s : Finset U} (hs : s ∈ Y.faces) (hσs : σ ⊆ s) {w : U}
    (hw : w ∈ σ) : insert a (s.erase w) ∈ (Y.stellarSubdivision σ a).faces := by
  refine star_faces.2 (.inr ⟨s.erase w, ?_, fun h => (mem_erase.1 (h hw)).1 rfl, rfl⟩)
  rwa [show σ ∪ s.erase w = s from Subset.antisymm (union_subset hσs (erase_subset _ _))
    fun u hu => if h : u = w then mem_union_left _ (h ▸ hw)
      else mem_union_right _ (mem_erase.2 ⟨h, hu⟩)]

/-- A face before a starring has at most four vertices and its triangles are in tetrahedra when
this holds after it. -/
theorem card_le_and_triangle {G : Finset (Finset U)}
    (hX : IsPendantComplex (Y.stellarSubdivision σ a) G) :
    (∀ s ∈ Y.faces, s.card ≤ 4) ∧
      ∀ s ∈ Y.faces, s.card = 3 → ∃ c ∈ Y.faces, c.card = 4 ∧ s ⊆ c := by
  have hchild : ∀ s ∈ Y.faces, ∃ c ∈ (Y.stellarSubdivision σ a).faces, c.card = s.card ∧
      ((σ ⊆ s ∧ ∃ w ∈ σ, c = insert a (s.erase w)) ∨ c = s) := fun s hs => by
    by_cases hσs : σ ⊆ s
    · obtain ⟨w, hw⟩ := card_pos.1 (show 0 < σ.card by omega)
      refine ⟨_, insert_erase_mem_star hs hσs hw, ?_, .inl ⟨hσs, w, hw, rfl⟩⟩
      rw [card_insert_of_notMem fun h => ha s hs (mem_of_mem_erase h), card_erase_of_mem (hσs hw)]
      have := card_pos.2 ⟨w, hσs hw⟩
      omega
    · exact ⟨s, star_faces.2 (.inl ⟨hs, hσs⟩), rfl, .inr rfl⟩
  have hle : ∀ s ∈ Y.faces, s.card ≤ 4 := fun s hs => by
    obtain ⟨c, hc, hcard, -⟩ := hchild s hs
    exact hcard ▸ hX.card_le c hc
  refine ⟨hle, fun s hs h3 => ?_⟩
  obtain ⟨c, hc, hcard, hform⟩ := hchild s hs
  obtain ⟨d, hd, hcd⟩ := hX.triangle c hc (hcard.trans h3)
  obtain ⟨hdX, hd4⟩ := (hX.mem_iff d).1 hd
  rcases star_faces.1 hdX with ⟨hdY, hn⟩ | ⟨r, hr, hn, rfl⟩
  · rcases hform with ⟨hσs, w, hw, rfl⟩ | rfl
    · exact absurd (hcd (mem_insert_self _ _)) (ha d hdY)
    · exact ⟨d, hdY, hd4, hcd⟩
  · have har : a ∉ r := fun h => ha _ hr (mem_union_right _ h)
    have hr3 : r.card = 3 := by rw [card_insert_of_notMem har] at hd4; omega
    obtain ⟨z, hz, hzr⟩ := not_subset.1 hn
    have hlt : r.card < (σ ∪ r).card := card_lt_card
      ⟨subset_union_right, fun h => hzr (h (mem_union_left _ hz))⟩
    refine ⟨σ ∪ r, hr, by have := hle _ hr; omega, fun u hu => ?_⟩
    rcases hform with ⟨hσs, w, hw, rfl⟩ | rfl
    · by_cases huw : u = w
      · exact mem_union_left _ (huw ▸ hw)
      · rcases mem_insert.1 (hcd (mem_insert_of_mem (mem_erase.2 ⟨huw, hu⟩))) with e | e
        · exact absurd (e ▸ hu) (ha s hs)
        · exact mem_union_right _ e
    · rcases mem_insert.1 (hcd hu) with e | e
      · exact absurd (e ▸ hu) (ha c hs)
      · exact mem_union_right _ e

omit hσ2 in
/-- The tetrahedra of a stellar subdivision. -/
theorem mem_starFacets_iff {F : Finset (Finset U)}
    (hmem : ∀ s, s ∈ F ↔ s ∈ Y.faces ∧ s.card = 4) (hle : ∀ s ∈ Y.faces, s.card ≤ 4)
    (c : Finset U) :
    c ∈ starFacets F σ a ↔ c ∈ (Y.stellarSubdivision σ a).faces ∧ c.card = 4 := by
  rw [mem_starFacets, star_faces]
  constructor
  · rintro (⟨hc, hn⟩ | ⟨s, hs, hσs, w, hw, rfl⟩)
    · exact ⟨.inl ⟨((hmem c).1 hc).1, hn⟩, ((hmem c).1 hc).2⟩
    · obtain ⟨hsY, hs4⟩ := (hmem s).1 hs
      refine ⟨star_faces.1 (insert_erase_mem_star hsY hσs hw), ?_⟩
      rw [card_insert_of_notMem fun h => ha s hsY (mem_of_mem_erase h),
        card_erase_of_mem (hσs hw), hs4]
  · rintro ⟨⟨hc, hn⟩ | ⟨r, hr, hn, rfl⟩, h4⟩
    · exact .inl ⟨(hmem c).2 ⟨hc, h4⟩, hn⟩
    · have har : a ∉ r := fun h => ha _ hr (mem_union_right _ h)
      rw [card_insert_of_notMem har] at h4
      obtain ⟨z, hz, hzr⟩ := not_subset.1 hn
      have hsub : insert z r ⊆ σ ∪ r :=
        insert_subset (mem_union_left _ hz) subset_union_right
      have heq : insert z r = σ ∪ r := eq_of_subset_of_card_le hsub (by
        rw [card_insert_of_notMem hzr]
        have := hle _ hr
        omega)
      refine .inr ⟨σ ∪ r, (hmem _).2 ⟨hr, ?_⟩, subset_union_left, z, hz, ?_⟩
      · rw [← heq, card_insert_of_notMem hzr]
        omega
      · rw [← heq, erase_insert hzr]

/-- A complex is one with pendant edges before a starring exactly when it is one after it; the
starring is then an equivalence and the junctions are the same. -/
theorem star_spec {F : Finset (Finset U)} (hY : IsPendantComplex Y F) :
    IsPendantComplex (Y.stellarSubdivision σ a) (starFacets F σ a) ∧
      IsJunction (Y.stellarSubdivision σ a) = IsJunction Y ∧
      RegionEquivalent noPorts (IsJunction Y) F (starFacets F σ a) := by
  set X := Y.stellarSubdivision σ a
  set F' := starFacets F σ a
  have hfY : ∀ s ∈ F, s ∈ Y.faces ∧ s.card = 4 := fun s hs => (hY.mem_iff s).1 hs
  have hfresh : ∀ s ∈ F, a ∉ s := fun s hs => ha s (hfY s hs).1
  have hmemX : ∀ c, c ∈ F' ↔ c ∈ X.faces ∧ c.card = 4 :=
    mem_starFacets_iff ha hY.mem_iff hY.card_le
  -- the junctions
  have hno : ¬IsJunction Y a := fun ⟨⟨s, hs, _, has⟩, _⟩ => ha s hs has
  have hin : ∀ u, u ≠ a →
      ((∃ c ∈ X.faces, c.card = 4 ∧ u ∈ c) ↔ ∃ s ∈ Y.faces, s.card = 4 ∧ u ∈ s) := by
    intro u hua
    constructor
    · rintro ⟨c, hc, hc4, huc⟩
      obtain ⟨h1, h2⟩ := starParent_mem hfresh ((hmemX c).2 ⟨hc, hc4⟩)
      exact ⟨_, (hfY _ h1).1, (hfY _ h1).2, h2 u huc hua⟩
    · rintro ⟨s, hs, hs4, hus⟩
      obtain ⟨c, hc, huc, -⟩ := exists_starChild (σ := σ) hfresh ((hY.mem_iff s).2 ⟨hs, hs4⟩) (A := {u})
        (singleton_subset_iff.2 hus) fun _ h => by
          have := card_le_card h
          rw [card_singleton] at this
          omega
      exact ⟨c, ((hmemX c).1 hc).1, ((hmemX c).1 hc).2, huc (mem_singleton_self u)⟩
  have hnone : (∀ s ∈ F, ¬σ ⊆ s) → F' = F := fun h => by
    ext c
    rw [mem_starFacets]
    exact ⟨fun hc => hc.elim And.left fun ⟨s, hs, hσs, _⟩ => absurd hσs (h s hs),
      fun hc => .inl ⟨hc, h c hc⟩⟩
  -- a face after the starring, at the new vertex or not
  have hjun : IsJunction X = IsJunction Y := by
    funext u
    refine propext ?_
    by_cases hua : u = a
    · subst hua
      refine iff_of_false ?_ hno
      rintro ⟨⟨c, hc, hc4, huc⟩, e, he, he2, hue, hout⟩
      have hcF := (hmemX c).2 ⟨hc, hc4⟩
      obtain ⟨s, hs, hσs⟩ : ∃ s ∈ F, σ ⊆ s := by
        by_contra hn
        push Not at hn
        exact hfresh c (hnone hn ▸ hcF) huc
      obtain ⟨x, hxe, hxu⟩ := exists_mem_ne (by omega : 1 < e.card) u
      rcases star_faces.1 he with ⟨heY, -⟩ | ⟨r, hr, -, rfl⟩
      · exact ha e heY hue
      · have hx : x ∈ r := (mem_insert.1 hxe).resolve_left hxu
        obtain ⟨s', hs', hsub⟩ : ∃ s' ∈ F, σ ∪ r ⊆ s' := by
          have := hY.card_le _ hr
          have h2 := card_le_card (subset_union_left (s₁ := σ) (s₂ := r))
          obtain h | h | h : (σ ∪ r).card = 2 ∨ (σ ∪ r).card = 3 ∨ (σ ∪ r).card = 4 := by omega
          · have : σ = σ ∪ r := eq_of_subset_of_card_le subset_union_left (by omega)
            exact ⟨s, hs, this ▸ hσs⟩
          · exact hY.triangle _ hr h
          · exact ⟨_, (hY.mem_iff _).2 ⟨hr, h⟩, Subset.rfl⟩
        obtain ⟨w, hw, hwx⟩ := exists_mem_ne (by omega : 1 < σ.card) x
        have hc' := insert_mem_starFacets (m := u) hs' (subset_union_left.trans hsub) hw
        refine hout _ ((hmemX _).1 hc').1 ((hmemX _).1 hc').2 ?_
        intro z hz
        rcases mem_insert.1 hz with rfl | hzr
        · exact mem_insert_self _ _
        · have : r = {x} := by
            have hur : u ∉ r := fun h => ha _ hr (mem_union_right _ h)
            rw [card_insert_of_notMem hur] at he2
            exact (eq_of_subset_of_card_le (singleton_subset_iff.2 hx) (by simp; omega)).symm
          rw [this, mem_singleton] at hzr
          subst hzr
          exact mem_insert_of_mem (mem_erase.2 ⟨hwx.symm, hsub (mem_union_right _ hx)⟩)
    refine and_congr (hin u hua) ⟨?_, ?_⟩
    · rintro ⟨e, he, he2, hue, hout⟩
      rcases star_faces.1 he with ⟨heY, hσe⟩ | ⟨r, hr, hn, rfl⟩
      · refine ⟨e, heY, he2, hue, fun s hs hs4 hes => ?_⟩
        obtain ⟨c, hc, hec, -⟩ :=
          exists_starChild (σ := σ) hfresh ((hY.mem_iff s).2 ⟨hs, hs4⟩) hes fun _ => hσe
        exact hout c ((hmemX c).1 hc).1 ((hmemX c).1 hc).2 hec
      · have hu : u ∈ r := (mem_insert.1 hue).resolve_left hua
        have har : a ∉ r := fun h => ha _ hr (mem_union_right _ h)
        have hru : r = {u} := by
          rw [card_insert_of_notMem har] at he2
          exact (eq_of_subset_of_card_le (singleton_subset_iff.2 hu) (by simp; omega)).symm
        subst hru
        have hout' : ∀ s ∈ F, ¬σ ∪ {u} ⊆ s := fun s hs hsub => by
          obtain ⟨w, hw, hwu⟩ := exists_mem_ne (by omega : 1 < σ.card) u
          have hc := insert_mem_starFacets (m := a) hs (subset_union_left.trans hsub) hw
          refine hout _ ((hmemX _).1 hc).1 ((hmemX _).1 hc).2 ?_
          exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.2
            (mem_insert_of_mem (mem_erase.2 ⟨hwu.symm, hsub (by simp)⟩)))
        have h2 : (σ ∪ {u}).card = 2 := by
          have := hY.card_le _ hr
          have h2 := card_le_card (subset_union_left (s₁ := σ) (s₂ := {u}))
          rcases (by omega : (σ ∪ {u}).card = 2 ∨ (σ ∪ {u}).card = 3 ∨ (σ ∪ {u}).card = 4) with
            h | h | h
          · exact h
          · obtain ⟨c, hc, hsub⟩ := hY.triangle _ hr h
            exact absurd hsub (hout' c hc)
          · exact absurd Subset.rfl (hout' _ ((hY.mem_iff _).2 ⟨hr, h⟩))
        exact ⟨_, hr, h2, by simp, fun s hs hs4 => hout' s ((hY.mem_iff s).2 ⟨hs, hs4⟩)⟩
    · rintro ⟨e, he, he2, hue, hout⟩
      by_cases hσe : σ ⊆ e
      · obtain rfl : σ = e := eq_of_subset_of_card_le hσe (by omega)
        have hnoF : ∀ s ∈ F, ¬σ ⊆ s := fun s hs => hout s (hfY s hs).1 (hfY s hs).2
        refine ⟨insert a {u}, star_faces.2 (.inr ⟨{u}, ?_, fun h => ?_, rfl⟩),
          by simp [Ne.symm hua], by simp, fun c hc hc4 hsub => ?_⟩
        · rwa [union_eq_left.2 (singleton_subset_iff.2 hue)]
        · have := card_le_card h
          rw [card_singleton] at this
          omega
        · exact hfresh c (hnone hnoF ▸ (hmemX c).2 ⟨hc, hc4⟩) (hsub (mem_insert_self _ _))
      · refine ⟨e, star_faces.2 (.inl ⟨he, hσe⟩), he2, hue, fun c hc hc4 hec => ?_⟩
        obtain ⟨h1, h2⟩ := starParent_mem hfresh ((hmemX c).2 ⟨hc, hc4⟩)
        exact hout _ (hfY _ h1).1 (hfY _ h1).2
          fun z hz => h2 z (hec hz) fun e' => ha e he (e' ▸ hz)
  -- the moves
  have hreq : RegionEquivalent noPorts (IsJunction Y) F F' := by
    by_cases h : ∃ s ∈ F, σ ⊆ s
    · obtain ⟨s, hs, hσs⟩ := h
      exact RegionEquivalent.star hσ2 hfresh hY.isRegion hY.edgesConnected hs hσs hno
    · push Not at h
      rw [hnone h]
      exact Relation.EqvGen.refl _
  refine ⟨⟨hmemX, ?_, ?_, (RegionEquivalent.isRegion_iff hreq).1 hY.isRegion,
    hY.edgesConnected.starFacets (fun s hs => (hfY s hs).2) hσ2 hfresh⟩, hjun, hreq⟩
  · intro c hc
    rcases star_faces.1 hc with ⟨hcY, -⟩ | ⟨r, hr, hn, rfl⟩
    · exact hY.card_le c hcY
    · obtain ⟨z, hz, hzr⟩ := not_subset.1 hn
      have hlt : r.card < (σ ∪ r).card := card_lt_card
        ⟨subset_union_right, fun h => hzr (h (mem_union_left _ hz))⟩
      have := hY.card_le _ hr
      have := card_insert_le a r
      omega
  · intro c hc h3
    rcases star_faces.1 hc with ⟨hcY, hn⟩ | ⟨r, hr, hn, rfl⟩
    · obtain ⟨s, hs, hcs⟩ := hY.triangle c hcY h3
      obtain ⟨d, hd, hcd, -⟩ := exists_starChild (σ := σ) hfresh hs hcs fun _ => hn
      exact ⟨d, hd, hcd⟩
    · have har : a ∉ r := fun h => ha _ hr (mem_union_right _ h)
      rw [card_insert_of_notMem har] at h3
      obtain ⟨z, hz, hzr⟩ := not_subset.1 hn
      have h2 : 3 ≤ (σ ∪ r).card := by
        have hlt : r.card < (σ ∪ r).card := card_lt_card
          ⟨subset_union_right, fun h => hzr (h (mem_union_left _ hz))⟩
        omega
      obtain ⟨s, hs, hsub⟩ : ∃ s ∈ F, σ ∪ r ⊆ s := by
        have := hY.card_le _ hr
        rcases (by omega : (σ ∪ r).card = 3 ∨ (σ ∪ r).card = 4) with h | h
        · exact hY.triangle _ hr h
        · exact ⟨_, (hY.mem_iff _).2 ⟨hr, h⟩, Subset.rfl⟩
      refine ⟨_, insert_mem_starFacets hs (subset_union_left.trans hsub) hz, insert_subset_insert _
        fun u hu => mem_erase.2 ⟨fun e => hzr (e ▸ hu), hsub (mem_union_right _ hu)⟩⟩

/-- A complex is one with pendant edges before a starring if it is one after it. -/
theorem exists_isPendantComplex {G : Finset (Finset U)}
    (hX : IsPendantComplex (Y.stellarSubdivision σ a) G) : ∃ F, IsPendantComplex Y F := by
  classical
  obtain ⟨hle, htri⟩ := card_le_and_triangle ha hσ2 hX
  let F := (G.image (starParent σ a)).filter fun s => s ∈ Y.faces ∧ s.card = 4
  have hmem : ∀ s, s ∈ F ↔ s ∈ Y.faces ∧ s.card = 4 := by
    refine fun s => ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_image.2 ?_, h⟩⟩
    by_cases hσs : σ ⊆ s
    · obtain ⟨w, hw⟩ := card_pos.1 (show 0 < σ.card by omega)
      refine ⟨_, (hX.mem_iff _).2 ⟨insert_erase_mem_star h.1 hσs hw, ?_⟩,
        starParent_insert (F := {s}) (by simpa using ha s h.1) (mem_singleton_self s) hσs hw⟩
      rw [card_insert_of_notMem fun e => ha s h.1 (mem_of_mem_erase e),
        card_erase_of_mem (hσs hw), h.2]
    · exact ⟨s, (hX.mem_iff s).2 ⟨star_faces.2 (.inl ⟨h.1, hσs⟩), h.2⟩,
        by rw [starParent, if_neg (ha s h.1)]⟩
  have heq : starFacets F σ a = G := by
    ext c
    rw [mem_starFacets_iff ha hmem hle, hX.mem_iff]
  have h4 : ∀ s ∈ F, s.card = 4 := fun s hs => ((hmem s).1 hs).2
  have hfresh : ∀ s ∈ F, a ∉ s := fun s hs => ha s ((hmem s).1 hs).1
  refine ⟨F, hmem, hle, fun s hs h3 => ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hc4, hsc⟩ := htri s hs h3
    exact ⟨c, (hmem c).2 ⟨hc, hc4⟩, hsc⟩
  · exact IsRegion.of_starFacets h4 hσ2 hfresh (heq ▸ hX.isRegion)
  · exact EdgesConnected.of_starFacets hσ2 hfresh (heq ▸ hX.edgesConnected)

end Star

open PreAbstractSimplicialComplex in
/-- A stellar subdivision is an equivalence of complexes with pendant edges, and each of the two
complexes is one if the other is. -/
theorem junctionEquivalent_stellarSubdivision {Y X : PreAbstractSimplicialComplex U}
    (h : IsStellarSubdivision Y X) :
    ((∃ F, IsPendantComplex Y F) ↔ ∃ G, IsPendantComplex X G) ∧ JunctionEquivalent Y X := by
  obtain ⟨σ, hσ, a, ha, rfl⟩ := h
  have hpos : 0 < σ.card := card_pos.2 (Y.isRelLowerSet_faces hσ).1
  by_cases hσ2 : 2 ≤ σ.card
  · refine ⟨⟨fun ⟨F, hF⟩ => ⟨_, (star_spec ha hσ2 hF).1⟩,
      fun ⟨G, hG⟩ => exists_isPendantComplex ha hσ2 hG⟩, ?_⟩
    intro F G hY hG α β P Q v v' hP hQ
    obtain ⟨hX, hjun, hreq⟩ := star_spec ha hσ2 hY
    obtain rfl := hX.unique hG
    rw [hjun]
    exact hreq.markedEquivalent hP hQ
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (show σ.card = 1 by omega)
    obtain ⟨heq, hgf, hfg⟩ := stellarSubdivision_singleton ha rfl
    refine ⟨⟨fun ⟨F, hF⟩ => ⟨_, heq ▸ (hF.map hgf).1⟩, fun ⟨G, hG⟩ => ?_⟩,
      heq ▸ JunctionEquivalent.map hgf⟩
    have hback : (Y.stellarSubdivision {x} a).map (Function.update id a x) = Y := by
      rw [heq]
      refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
      simp only [PreAbstractSimplicialComplex.map, Set.image_image, Finset.image_image,
        Set.mem_image]
      refine ⟨fun ⟨s, hs, he⟩ => ?_, fun ht => ⟨t, ht, ?_⟩⟩
      · have : s.image (Function.update id a x ∘ Function.update id x a) = s :=
          (Finset.image_congr fun u hu => hgf s hs u hu).trans Finset.image_id
        rwa [← he, this]
      · exact (Finset.image_congr fun u hu => hgf t ht u hu).trans Finset.image_id
    exact ⟨_, hback ▸ (hG.map hfg).1⟩

open PreAbstractSimplicialComplex in
/-- Stellar moves from a complex with pendant edges are equivalences of such complexes. -/
theorem exists_junctionEquivalent_of_stellar {X Y : PreAbstractSimplicialComplex U}
    {F : Finset (Finset U)} (hX : IsPendantComplex X F)
    (h : Relation.ReflTransGen (fun A B => IsStellarSubdivision A B ∨ IsStellarSubdivision B A)
      X Y) :
    ∃ G, IsPendantComplex Y G ∧ JunctionEquivalent X Y := by
  induction h with
  | refl => exact ⟨F, hX, .refl X⟩
  | @tail A B _ hAB ih =>
    obtain ⟨G, hA, hXA⟩ := ih
    rcases hAB with hs | hs
    · obtain ⟨H, hH⟩ := (junctionEquivalent_stellarSubdivision hs).1.1 ⟨G, hA⟩
      exact ⟨H, hH, hXA.trans hA (junctionEquivalent_stellarSubdivision hs).2⟩
    · obtain ⟨H, hH⟩ := (junctionEquivalent_stellarSubdivision hs).1.2 ⟨G, hA⟩
      exact ⟨H, hH, hXA.trans hA (junctionEquivalent_stellarSubdivision hs).2.symm⟩

end TetrahedralGluing
