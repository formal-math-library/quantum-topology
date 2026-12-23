/-
Bistellar moves of the second surface of a relative complex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement
import Canon.Lemmas.SimplicialComplex.FlipOrientation
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# Relative complexes and bistellar moves

A bistellar move replaces the facets of a tetrahedron `A ∪ B` opposite to the vertices `A` by
those opposite to `B`: for two vertices against two this exchanges a diagonal, for three against
one it removes a vertex of three triangles.  A relative complex into the first surface, with the
tetrahedron added, is the old one glued to a relative complex of one tetrahedron along the
triangles that are replaced.

## Main definitions

* `IsBistellar`: the second complex is the first after a bistellar move.
* `IsFlip`: the second surface is the first with the diagonal `ab` exchanged for `cd`.

## Main results

* `isBistellar_merge`: a vertex of three triangles is removed by a bistellar move.
* `IsBistellar.exists_isPartialComposite`: the enlarged relative complex is the old one glued to
  a relative complex of one tetrahedron.
-/

open Function PreAbstractSimplicialComplex TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Four different entries make an injective tuple. -/
theorem injective_tuple {α : Type*} {p q r w : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : w ≠ p) (hq : w ≠ q) (hr : w ≠ r) : Injective ![p, q, r, w] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hpq.symm, hpr.symm, hqr.symm]

/-- The entries of a tuple of four. -/
theorem image_tuple {α : Type*} [DecidableEq α] (p q r w : α) :
    Finset.univ.image ![p, q, r, w] = {p, q, r, w} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

variable {n n' n₀ m m'' : ℕ} {ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S₀ : DiscClosure K₀ P₀ v₀}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

/-- A triangle is the set of vertices of an ordered one. -/
theorem exists_triangleVertices_eq {s : Finset (Fin n)} (hs : s ∈ K.faces) (h3 : s.card = 3) :
    ∃ t : K.OrdTriangle, triangleVertices t = s := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  obtain ⟨t, ht⟩ := exists_triangle_of_mem_linkEdges (x := x) (e := s.erase x)
    (mem_linkEdges.2 ⟨by rw [Finset.card_erase_of_mem hx, h3], Finset.notMem_erase _ _,
      by rwa [Finset.insert_erase hx]⟩)
  exact ⟨t, ht.trans (Finset.insert_erase hx)⟩

/-- The complex `K'`, its vertices numbered by `φ` as those of `K`, is `K` with the facets of
the tetrahedron `A ∪ B` opposite to the vertices `A` replaced by those opposite to `B`. -/
structure IsBistellar (K : PreAbstractSimplicialComplex (Fin n))
    (K' : PreAbstractSimplicialComplex (Fin n')) (A B : Finset (Fin n)) (φ : Fin n' → Fin n) :
    Prop where
  strictMono : StrictMono φ
  nonempty_left : A.Nonempty
  nonempty_right : B.Nonempty
  disjoint : Disjoint A B
  card_union : (A ∪ B).card = 4
  eq_singleton : ∀ i, i ∉ Set.range φ → B = {i}
  facet_mem : ∀ i ∈ A, (A ∪ B).erase i ∈ K.faces
  notMem : A ∉ K.faces
  subset_union : ∀ s ∈ K.faces, B ⊆ s → s ⊆ A ∪ B
  faces_iff : ∀ s, s ∈ K'.faces ↔ (s.image φ ∈ K.faces ∧ ¬B ⊆ s.image φ) ∨
    s.Nonempty ∧ ∃ i ∈ B, s.image φ ⊆ (A ∪ B).erase i

/-- **A vertex of three triangles is removed by a bistellar move.** -/
theorem isBistellar_merge {a b c x : Fin n} {φ : Fin n' → Fin n} (hφ : StrictMono φ)
    (hrange : ∀ i, i ∈ Set.range φ ↔ i ≠ x)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    (htri : {x, b, c} ∈ K.faces ∧ {a, x, c} ∈ K.faces ∧ {a, b, x} ∈ K.faces)
    (habc : {a, b, c} ∉ K.faces) (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x})
    (hfaces : ∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces ∨ s.image φ = {a, b, c}) :
    IsBistellar K K' {a, b, c} {x} φ := by
  obtain ⟨hab, hac, hax, hbc, hbx, hcx⟩ := hne
  have hU : ({a, b, c} ∪ {x} : Finset (Fin n)) = {a, b, c, x} := by ext; simp
  have herase : ({a, b, c} ∪ {x} : Finset (Fin n)).erase x = {a, b, c} := by
    ext i; simp; grind
  refine
    { strictMono := hφ
      nonempty_left := Finset.insert_nonempty _ _
      nonempty_right := Finset.singleton_nonempty _
      disjoint := by simp [hax.symm, hbx.symm, hcx.symm]
      card_union := by rw [hU]; simp [hab, hac, hax, hbc, hbx, hcx]
      eq_singleton := fun i hi => by rw [show i = x from not_not.1 (mt (hrange i).2 hi)]
      facet_mem := fun i hi => ?_
      notMem := habc
      subset_union := fun s hs hx => hU ▸ hstar s hs (hx (Finset.mem_singleton_self x))
      faces_iff := fun s => ?_ }
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · convert htri.1 using 1; ext; simp; grind
    · convert htri.2.1 using 1; ext; simp; grind
    · convert htri.2.2 using 1; ext; simp; grind
  rw [hfaces s]
  simp only [Finset.mem_singleton, exists_eq_left, herase, Finset.singleton_subset_iff]
  have hxs : x ∉ s.image φ := fun h => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact (hrange x).1 ⟨j, hj⟩ rfl
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, hxs⟩
    · exact Or.inr ⟨Finset.image_nonempty.1 (h ▸ Finset.insert_nonempty _ _), h.subset⟩
  · rintro (⟨h, -⟩ | ⟨hs, h⟩)
    · exact Or.inl h
    · by_cases he : s.image φ = {a, b, c}
      · exact Or.inr he
      refine Or.inl ?_
      obtain ⟨i, hi, hni⟩ := Finset.exists_of_ssubset (h.ssubset_of_ne he)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_faces_of_subset htri.1 (fun z hz => by
          have := h hz; simp at this ⊢; grind) (hs.image φ)
      · exact mem_faces_of_subset htri.2.1 (fun z hz => by
          have := h hz; simp at this ⊢; grind) (hs.image φ)
      · exact mem_faces_of_subset htri.2.2 (fun z hz => by
          have := h hz; simp at this ⊢; grind) (hs.image φ)

namespace IsBistellar

variable {A B : Finset (Fin n)} {φ : Fin n' → Fin n} (h : IsBistellar K K' A B φ)

include h in
/-- A simplex of the new complex either was one, or has all of `A`. -/
theorem mem_or_subset {s : Finset (Fin n')} (hs : s ∈ K'.faces) :
    (s.image φ ∈ K.faces ∧ ¬B ⊆ s.image φ) ∨
      A ⊆ s.image φ ∧ ∃ i ∈ B, s.image φ ⊆ (A ∪ B).erase i := by
  refine ((h.faces_iff s).1 hs).elim Or.inl fun ⟨hne, i, hi, hsub⟩ => ?_
  by_cases hA : A ⊆ s.image φ
  · exact Or.inr ⟨hA, i, hi, hsub⟩
  obtain ⟨j, hj, hjs⟩ := Finset.not_subset.1 hA
  exact Or.inl ⟨mem_faces_of_subset (h.facet_mem j hj)
    (fun z hz => Finset.mem_erase.2 ⟨fun e => hjs (e ▸ hz), Finset.mem_of_mem_erase (hsub hz)⟩)
    (hne.image φ), fun hB => Finset.notMem_erase i (A ∪ B) (hsub (hB hi))⟩

variable (W : RelativeComplex S₀ S L Q)

include h in
/-- The vertices `B` span no simplex of the first surface of a relative complex: the edges they
lie in have a triangle on each side. -/
theorem not_subset_source {s : Finset (Fin n₀)} (hs : s ∈ K₀.faces) :
    ¬B.image W.target ⊆ s.image W.source := by
  classical
  intro hsub
  obtain ⟨s', hs's, hs'⟩ := Finset.subset_image_iff.1 hsub
  have hs'K : s' ∈ K₀.faces := mem_faces_of_subset hs hs's
    (Finset.image_nonempty.1 (hs' ▸ h.nonempty_right.image _))
  obtain ⟨i₀, hi₀⟩ := h.nonempty_left
  obtain ⟨j, d, hd, hsd⟩ := W.common_faces s' hs'K B (mem_faces_of_subset (h.facet_mem i₀ hi₀)
    (fun z hz => Finset.mem_erase.2 ⟨fun e => Finset.disjoint_left.1 h.disjoint hi₀ (e ▸ hz),
      Finset.mem_union_right _ hz⟩) h.nonempty_right) hs'
  have hmem : (W.source d.1.1, W.source d.1.2) ∈
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map
        fun y => (W.target y.1.1, W.target y.1.2) :=
    W.disc_sides j ▸ List.mem_map.2 ⟨d, hd, rfl⟩
  obtain ⟨y, hy, hyd⟩ := List.mem_map.1 hmem
  obtain ⟨h1, h2⟩ := Prod.mk.inj hyd
  have hyj : S.face y = Sum.inr j := (StringNet.mem_walk_base_iff S.toMap S.base.2 _ _).1 hy
  have hB : B ⊆ {y.1.1, y.1.2} := by
    rw [← Finset.image_subset_image_iff W.target_strictMono.injective, Finset.image_insert,
      Finset.image_singleton, h1, h2, ← hs']
    exact (Finset.image_subset_image hsd).trans (by simp)
  -- two vertices of `A` are off the edge, and opposite to them are the two triangles
  have hpair := h.subset_union _ y.2.2 hB
  obtain ⟨i, hi, k, hk, hik⟩ : ∃ i ∈ A \ {y.1.1, y.1.2}, ∃ k ∈ A \ {y.1.1, y.1.2}, i ≠ k := by
    refine Finset.one_lt_card.1 ?_
    have e : (A ∪ B) \ {y.1.1, y.1.2} = A \ {y.1.1, y.1.2} := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hB, Finset.union_empty]
    rw [← e, Finset.card_sdiff_of_subset hpair, h.card_union, Finset.card_pair y.2.1]
    norm_num
  simp only [Finset.mem_sdiff] at hi hk
  have htri : ∀ l ∈ A, l ∉ ({y.1.1, y.1.2} : Finset (Fin n)) →
      ∃ t : K.OrdTriangle, triangleVertices t = (A ∪ B).erase l ∧
        S.face y.swap = Sum.inl t := fun l hl hly => by
    obtain ⟨t, ht⟩ := exists_triangleVertices_eq (h.facet_mem l hl)
      (by rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hl), h.card_union])
    refine ⟨t, ht, (face_eq_or_face_swap_eq S (d := y) (t := t) ?_).resolve_left
      (hyj ▸ Sum.inr_ne_inl)⟩
    rw [ht]
    exact fun z hz => Finset.mem_erase.2 ⟨fun e => hly (e ▸ hz), hpair hz⟩
  obtain ⟨t, ht, hft⟩ := htri i hi.1 hi.2
  obtain ⟨t', ht', hft'⟩ := htri k hk.1 hk.2
  rw [← Sum.inl.inj (hft.symm.trans hft'), ht] at ht'
  have := Finset.mem_erase.2 ⟨hik, Finset.mem_union_left B hi.1⟩
  rw [← ht'] at this
  exact Finset.notMem_erase i _ this

include h in
/-- A simplex of the old complex inside the tetrahedron lies in one of the replaced triangles. -/
theorem exists_subset_facet (hnew : A.image W.target ∉ L.faces) {t : Finset (Fin m)}
    (ht : t ∈ L.faces) (hsub : t ⊆ (A ∪ B).image W.target) :
    ∃ i ∈ A, t ⊆ ((A ∪ B).erase i).image W.target := by
  obtain ⟨z, hz, hzt⟩ := Finset.not_subset.1 fun hA =>
    hnew (mem_faces_of_subset ht hA (h.nonempty_left.image _))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
  refine ⟨i, hi, fun y hy => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hsub hy)
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨fun e => hzt (e ▸ hy), hj⟩)

section Layered

variable {L'' : PreAbstractSimplicialComplex (Fin m'')} {Q'' : Set (Fin 4 → Fin m'')}
  {f : Fin m → Fin m''} (hf : StrictMono f)
  (hfaces : ∀ s, s ∈ L''.faces ↔ (∃ t ∈ L.faces, t.image f = s) ∨
    s.Nonempty ∧ s ⊆ (A ∪ B).image (f ∘ W.target))
  (hQ : L''.IsOrientation Q'')
  (hold : ∀ u : Fin 4 → Fin m, Injective u → Finset.univ.image u ∈ L.faces →
    (f ∘ u ∈ Q'' ↔ u ∈ Q))
  (hnew : A.image W.target ∉ L.faces)

include h hf hfaces hQ hold hnew in
/-- The new tetrahedron, read with a vertex `i` of `A` last, has the sign that the triangle
opposite to `i` has in the surface under it. -/
theorem tetrahedron_mem_iff {i : Fin n} (hi : i ∈ A) {u : Fin 3 → Fin n} (hu : StrictMono u)
    (hus : Finset.univ.image u = (A ∪ B).erase i) :
    ![f (W.target (u 0)), f (W.target (u 1)), f (W.target (u 2)), f (W.target i)] ∈ Q'' ↔
      u ∈ P := by
  classical
  have hfi := hf.injective
  have hTi := W.target_strictMono.injective
  have h3 : ((A ∪ B).erase i).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hi), h.card_union]
  obtain ⟨z, ⟨hz, hsub, hz4⟩, -⟩ := existsUnique_image_target (h.facet_mem i hi) h3 W
  obtain ⟨y, hyz, hy⟩ : ∃ y ∈ z, y ∉ ((A ∪ B).erase i).image W.target :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [hz4, Finset.card_image_of_injective _ hTi, h3]; norm_num)
  rw [← hus, Finset.image_image] at hy hsub
  have hne : ∀ j, W.target (u j) ≠ y := fun j e =>
    hy (Finset.mem_image.2 ⟨j, Finset.mem_univ _, e⟩)
  have hud : ∀ j, i ≠ u j := fun j e => Finset.notMem_erase i (A ∪ B)
    (hus ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, e.symm⟩)
  have hv : Injective ![W.target (u 0), W.target (u 1), W.target (u 2), y] :=
    injective_tuple (hTi.ne (hu.injective.ne (by decide))) (hTi.ne (hu.injective.ne (by decide)))
      (hTi.ne (hu.injective.ne (by decide))) (hne 0).symm (hne 1).symm (hne 2).symm
  have hvL : Finset.univ.image ![W.target (u 0), W.target (u 1), W.target (u 2), y] ∈ L.faces :=
    mem_faces_of_subset hz (by
      intro q hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      fin_cases j
      exacts [hsub (Finset.mem_image_of_mem _ (Finset.mem_univ 0)),
        hsub (Finset.mem_image_of_mem _ (Finset.mem_univ 1)),
        hsub (Finset.mem_image_of_mem _ (Finset.mem_univ 2)), hyz])
      (Finset.univ_nonempty.image _)
  have key := W.target_orientation u y hu (hus ▸ h.facet_mem i hi) (fun ⟨j, hj⟩ => hne j hj) hvL
  have hdy : y ≠ W.target i := fun e => hnew (mem_faces_of_subset hz (fun q hq => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    by_cases hji : j = i
    · exact hji ▸ e ▸ hyz
    · refine hsub ?_
      rw [← Finset.image_image, hus]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hji, Finset.mem_union_left _ hj⟩))
    (h.nonempty_left.image _))
  rw [← hold _ hv hvL] at key
  have hfv : f ∘ ![W.target (u 0), W.target (u 1), W.target (u 2), y] =
      ![f (W.target (u 0)), f (W.target (u 1)), f (W.target (u 2)), f y] := by
    funext j; fin_cases j <;> rfl
  rw [hfv] at key
  have hswap : Equiv.swap (f y) (f (W.target i)) ∘
      ![f (W.target (u 0)), f (W.target (u 1)), f (W.target (u 2)), f y] =
      ![f (W.target (u 0)), f (W.target (u 1)), f (W.target (u 2)), f (W.target i)] := by
    funext j
    fin_cases j
    exacts [Equiv.swap_apply_of_ne_of_ne (hfi.ne (hne 0)) ((hfi.comp hTi).ne (hud 0).symm),
      Equiv.swap_apply_of_ne_of_ne (hfi.ne (hne 1)) ((hfi.comp hTi).ne (hud 1).symm),
      Equiv.swap_apply_of_ne_of_ne (hfi.ne (hne 2)) ((hfi.comp hTi).ne (hud 2).symm),
      Equiv.swap_apply_left _ _]
  have hX : Finset.univ.image
      ![f (W.target (u 0)), f (W.target (u 1)), f (W.target (u 2)), f (W.target i)] ∈
        L''.faces := by
    refine (hfaces _).2 (Or.inr ⟨Finset.univ_nonempty.image _, fun q hq => ?_⟩)
    have hu' : ∀ j, u j ∈ A ∪ B := fun j => Finset.mem_of_mem_erase
      (hus ▸ Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩ : u j ∈ (A ∪ B).erase i)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    fin_cases j
    exacts [Finset.mem_image_of_mem _ (hu' 0), Finset.mem_image_of_mem _ (hu' 1),
      Finset.mem_image_of_mem _ (hu' 2),
      Finset.mem_image_of_mem (f ∘ W.target) (Finset.mem_union_left B hi)]
  rw [← hswap, hQ.swap_comp_mem_iff_of_notMem (hfv ▸ hfi.comp hv)
    ((hfaces _).2 (Or.inl ⟨_, hvL, by rw [Finset.image_image, hfv]⟩))
    (by rw [image_tuple]; simp) (by
      rw [image_tuple]
      simp [hTi.eq_iff, hud, hfi.eq_iff, Ne.symm hdy]) (by rwa [hswap])]
  tauto

include h hf hfaces hQ hold hnew in
open Classical TuraevViro.Excision in
/-- **The layered complex is the old one glued to one tetrahedron** along the replaced triangles;
one of these, `t`, opposite to `i`, fixes the sign. -/
theorem exists_isPartialComposite {nA nB mR mM : ℕ} {ι' : Type}
    {KA : PreAbstractSimplicialComplex (Fin nA)} {PA : Set (Fin 3 → Fin nA)} {vA : ι' → Fin nA}
    {KB : PreAbstractSimplicialComplex (Fin nB)} {PB : Set (Fin 3 → Fin nB)} {vB : ι' → Fin nB}
    {SA : DiscClosure KA PA vA} {SB : DiscClosure KB PB vB}
    {LR : PreAbstractSimplicialComplex (Fin mR)} {QR : Set (Fin 4 → Fin mR)}
    {R : RelativeComplex SA SB LR QR} {M : PreAbstractSimplicialComplex (Fin mM)}
    {e : Fin nA → Fin n} {e' : Fin nB → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
    {g : Fin mR → Fin mM} (hR : IsReplacement R S S' M e e' q q' g) (hq' : ∀ x, q' x = q (φ x))
    (W'' : RelativeComplex S₀ S' L'' Q'') (hsource : ∀ x, W''.source x = f (W.source x))
    (htarget : ∀ x, W''.target x = f (W.target (φ x)))
    (hg : Finset.univ.image g = (A ∪ B).image q) (huniv : Finset.univ ∈ LR.faces)
    {t : Fin 3 → Fin nA} (ht : StrictMono t) (htA : Finset.univ.image t ∈ KA.faces) {i : Fin n}
    (hi : i ∈ A) (hte : Finset.univ.image (e ∘ t) = (A ∪ B).erase i)
    (hsign : t ∈ PA ↔ e ∘ t ∈ P) :
    ∃ p, IsPartialComposite W'' W hR f p := by
  have hfi := hf.injective
  have hTi := W.target_strictMono.injective
  have hgi := hR.source_pushout.strictMono_inr.injective
  have hqs : Surjective q := fun x => by
    rcases hR.source_pushout.mem_range_vertex x with hx | ⟨y, rfl⟩
    · exact hx
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ y))
      exact ⟨z, hz⟩
  let E : Fin n ≃o Fin mM :=
    hR.source_pushout.strictMono_inl.orderIsoOfSurjective q hqs
  have hE : ∀ x, E.symm (q x) = x := E.symm_apply_apply
  let p : Fin mM → Fin m'' := f ∘ W.target ∘ E.symm
  have hpq : ∀ x, p (q x) = f (W.target x) := fun x => congrArg (f ∘ W.target) (hE x)
  have hXsub : ∀ s : Finset (Fin mR),
      ((s.image g).image E.symm) ⊆ (A ∪ B) := fun s z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1
      (hg ▸ Finset.image_subset_image (Finset.subset_univ s) hy)
    rwa [hE]
  refine ⟨p,
    { replacement := hR, pushout := ?_, source_eq := hsource, target_eq := ?_
      orientation_left := fun σ => hold σ.toFun σ.toFun_injective
        (σ.image_toFun ▸ σ.verts_mem)
      orientation_right := ?_ }⟩
  · refine
      { strictMono_left := W.target_strictMono, strictMono_right := hR.source_pushout.strictMono_inl
        strictMono_inl := hf
        strictMono_inr := hf.comp (W.target_strictMono.comp E.symm.strictMono)
        image_left_mem := W.image_target_mem
        image_right_mem := hR.source_pushout.image_inl_mem
        comp_eq := fun x => (hpq x).symm
        faces_iff := fun s => ?_
        common := fun x hx x' hx' he => ?_
        singleton_mem_left := W.singleton_mem
        singleton_mem_right := hR.source_pushout.singleton_mem
        singleton_mem := W''.singleton_mem }
    · constructor
      · intro hs
        rcases (hfaces s).1 hs with hs | ⟨hne, hs⟩
        · exact Or.inl hs
        obtain ⟨x, hx, rfl⟩ := Finset.subset_image_iff.1 hs
        obtain ⟨y, -, hy⟩ := Finset.subset_image_iff.1
          (hg ▸ Finset.image_subset_image hx : x.image q ⊆ Finset.univ.image g)
        refine Or.inr ⟨_, hR.source_pushout.image_inr_mem y (mem_faces_of_subset huniv
          (Finset.subset_univ y) (Finset.image_nonempty.1 (hy ▸
            (Finset.image_nonempty.1 hne).image q))), ?_⟩
        rw [hy, Finset.image_image]
        exact Finset.image_congr fun z _ => hpq z
      · rintro (hs | ⟨y, hy, rfl⟩)
        · exact (hfaces _).2 (Or.inl hs)
        rcases (hR.source_pushout.faces_iff y).1 hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · refine (hfaces _).2 (Or.inl ⟨x.image W.target, W.image_target_mem x hx, ?_⟩)
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun z _ => (hpq z).symm
        · refine (hfaces _).2 (Or.inr ⟨((LR.isRelLowerSet_faces hx).1.image g).image p, ?_⟩)
          rw [show p = (f ∘ W.target) ∘ E.symm from rfl,
            ← Finset.image_image (f := E.symm) (g := f ∘ W.target)]
          exact Finset.image_subset_image (hXsub x)
    · have he' : x = (x'.image E.symm).image W.target := Finset.image_injective hfi (by
        rw [he, Finset.image_image, Finset.image_image]; rfl)
      refine ⟨x'.image E.symm, ?_, he'.symm⟩
      rcases (hR.source_pushout.faces_iff x').1 hx' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rwa [Finset.image_image, show (E.symm : Fin mM → Fin n) ∘ q = id from funext hE,
          Finset.image_id]
      · have hne := ((LR.isRelLowerSet_faces hy).1.image g).image E.symm
        obtain ⟨l, hl, hX⟩ := h.exists_subset_facet W hnew (he' ▸ hx)
          (Finset.image_subset_image (hXsub y))
        rw [Finset.image_subset_image_iff hTi] at hX
        exact mem_faces_of_subset (h.facet_mem l hl) hX hne
  · intro x
    rw [htarget, hq']
    exact (hpq (φ x)).symm
  · intro σ
    have hmR : Fintype.card (Fin mR) = 4 := by
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hgi, hg,
        Finset.card_image_of_injective _ hR.source_pushout.strictMono_inl.injective]
      exact h.card_union
    obtain ⟨y, hy⟩ : ∃ y, g y = q i := by
      simpa using (hg.symm ▸ Finset.mem_image_of_mem q (Finset.mem_union_left B hi) :
        q i ∈ Finset.univ.image g)
    have hsrc : ∀ j, g (R.source (t j)) = q (e (t j)) := fun j =>
      (hR.source_pushout.comp_eq (t j)).symm
    have hyt : y ∉ Set.range (R.source ∘ t) := by
      rintro ⟨j, hj⟩
      have : i ∈ Finset.univ.image (e ∘ t) := Finset.mem_image.2 ⟨j, Finset.mem_univ _,
        hR.source_pushout.strictMono_inl.injective
          ((hsrc j).symm.trans ((congrArg g (show R.source (t j) = y from hj)).trans hy))⟩
      rw [hte] at this
      exact Finset.notMem_erase i _ this
    have hti := R.source_strictMono.injective.comp ht.injective
    have hv : Injective ![R.source (t 0), R.source (t 1), R.source (t 2), y] :=
      injective_tuple (hti.ne (show (0 : Fin 3) ≠ 1 by decide))
        (hti.ne (show (0 : Fin 3) ≠ 2 by decide)) (hti.ne (show (1 : Fin 3) ≠ 2 by decide))
        (fun e => hyt ⟨0, e.symm⟩) (fun e => hyt ⟨1, e.symm⟩) fun e => hyt ⟨2, e.symm⟩
    have hvb : Bijective ![R.source (t 0), R.source (t 1), R.source (t 2), y] :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨hv, by simp [hmR]⟩
    have hσb : Bijective σ.toFun :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨σ.toFun_injective, by simp [hmR]⟩
    let π := (Equiv.ofBijective _ hσb).trans (Equiv.ofBijective _ hvb).symm
    have hπ : σ.toFun = ![R.source (t 0), R.source (t 1), R.source (t 2), y] ∘ π :=
      funext fun j => ((Equiv.ofBijective _ hvb).apply_symm_apply (σ.toFun j)).symm
    have hpv : (p ∘ g) ∘ ![R.source (t 0), R.source (t 1), R.source (t 2), y] =
        ![f (W.target ((e ∘ t) 0)), f (W.target ((e ∘ t) 1)), f (W.target ((e ∘ t) 2)),
          f (W.target i)] := by
      funext j
      fin_cases j
      exacts [(congrArg p (hsrc 0)).trans (hpq _), (congrArg p (hsrc 1)).trans (hpq _),
        (congrArg p (hsrc 2)).trans (hpq _), (congrArg p hy).trans (hpq i)]
    have hvm :
        Finset.univ.image ![R.source (t 0), R.source (t 1), R.source (t 2), y] ∈ LR.faces := by
      rwa [Finset.image_univ_of_surjective hvb.2]
    have h1 := R.source_orientation t y ht htA hyt hvm
    have hpg : Injective ((p ∘ g) ∘ ![R.source (t 0), R.source (t 1), R.source (t 2), y]) :=
      ((hf.comp (W.target_strictMono.comp E.symm.strictMono)).injective.comp hgi).comp hv
    have hpgm : Finset.univ.image
        ((p ∘ g) ∘ ![R.source (t 0), R.source (t 1), R.source (t 2), y]) ∈ L''.faces := by
      refine (hfaces _).2 (Or.inr ⟨Finset.univ_nonempty.image _, ?_⟩)
      rw [← Finset.image_image, ← Finset.image_image, show p = (f ∘ W.target) ∘ E.symm from rfl,
        ← Finset.image_image (f := E.symm) (g := f ∘ W.target)]
      exact Finset.image_subset_image (hXsub _)
    rw [hπ, ← comp_assoc, hQ.comp_perm_mem_iff hpg hpgm,
      R.isOrientation.comp_perm_mem_iff hv hvm, hpv, h1, hsign,
      h.tetrahedron_mem_iff W hf hfaces hQ hold hnew hi
        (hR.source_pushout.strictMono_left.comp ht) hte]

end Layered

end IsBistellar

/-- The surface `S'` is the surface `S` with the diagonal `ab` of the quadrilateral of the
triangles `abc` and `abd` exchanged for `cd`; `φ` numbers the vertices of `S'` as those of `S`. -/
structure IsFlip (S : DiscClosure K P v) (S' : DiscClosure K' P' v') (a b c d : Fin n)
    (φ : Fin n' → Fin n) : Prop where
  strictMono : StrictMono φ
  surjective : Surjective φ
  ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  left_mem : {a, b, c} ∈ K.faces
  right_mem : {a, b, d} ∈ K.faces
  edge_notMem : {c, d} ∉ K.faces
  faces_iff : ∀ s, s ∈ K'.faces ↔ (s.image φ ∈ K.faces ∧ ¬{a, b} ⊆ s.image φ) ∨
    s.Nonempty ∧ (s.image φ ⊆ {a, c, d} ∨ s.image φ ⊆ {b, c, d})
  positive_iff : ∀ t : Fin 3 → Fin n', StrictMono t → Finset.univ.image (φ ∘ t) ∈ K.faces →
    ¬{a, b} ⊆ Finset.univ.image (φ ∘ t) → (t ∈ P' ↔ φ ∘ t ∈ P)
  disc_sides : ∀ j, (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map
      (fun x => (φ x.1.1, φ x.1.2)) =
    (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map fun x => (x.1.1, x.1.2)

namespace IsFlip

variable {a b c d : Fin n} {φ : Fin n' → Fin n} (h : IsFlip S S' a b c d φ)

include h in
/-- The two triangles on the diagonal are on the two sides of it. -/
theorem eq_or_eq_of_pair_subset {t : K.OrdTriangle} (ht : {a, b} ⊆ triangleVertices t) :
    triangleVertices t = {a, b, c} ∨ triangleVertices t = {a, b, d} := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  obtain ⟨tc, htc⟩ := exists_triangleVertices_eq h.left_mem
    (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  obtain ⟨td, htd⟩ := exists_triangleVertices_eq h.right_mem
    (Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩)
  let e : K.Dart := ⟨(a, b), hab, mem_faces_of_subset h.left_mem
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
  have hsub : ∀ u : K.OrdTriangle, {a, b} ⊆ triangleVertices u →
      S.face e = Sum.inl u ∨ S.face e.swap = Sum.inl u := fun u hu =>
    face_eq_or_face_swap_eq S (d := e) hu
  have hne : tc ≠ td := by
    rintro rfl
    have : c ∈ ({a, b, d} : Finset (Fin n)) := htd ▸ htc.symm ▸ by simp
    simp [hac.symm, hbc.symm, hcd] at this
  have h1 := hsub tc (by rw [htc]; simp [Finset.insert_subset_iff])
  have h2 := hsub td (by rw [htd]; simp [Finset.insert_subset_iff])
  rw [← htc, ← htd]
  rcases hsub t ht with h3 | h3 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  all_goals
    first
    | exact Or.inl (congrArg _ (Sum.inl.inj (h3.symm.trans h1)))
    | exact Or.inr (congrArg _ (Sum.inl.inj (h3.symm.trans h2)))
    | exact absurd (Sum.inl.inj (h1.symm.trans h2)) hne

include h in
/-- A simplex with the diagonal is one of the two triangles or the diagonal itself. -/
theorem subset_of_pair_subset {s : Finset (Fin n)} (hs : s ∈ K.faces) (hab : {a, b} ⊆ s) :
    s ⊆ {a, b, c} ∨ s ⊆ {a, b, d} := by
  obtain ⟨u, hu, hsu, hu3⟩ := exists_triangle_superset S hs
  obtain ⟨t, rfl⟩ := exists_triangleVertices_eq hu hu3
  exact (h.eq_or_eq_of_pair_subset (hab.trans hsu)).imp hsu.trans_eq hsu.trans_eq

include h in
/-- A flip is a bistellar move of two vertices against two. -/
theorem isBistellar : IsBistellar K K' {c, d} {a, b} φ := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h.ne
  have hU : ({c, d} ∪ {a, b} : Finset (Fin n)) = {a, b, c, d} := by ext; simp; tauto
  have ea : ({c, d} ∪ {a, b} : Finset (Fin n)).erase a = {b, c, d} := by ext; simp; grind
  have eb : ({c, d} ∪ {a, b} : Finset (Fin n)).erase b = {a, c, d} := by ext; simp; grind
  refine
    { strictMono := h.strictMono
      nonempty_left := Finset.insert_nonempty _ _
      nonempty_right := Finset.insert_nonempty _ _
      disjoint := by simp [hac, had, hbc, hbd]
      card_union := by rw [hU]; simp [hab, hac, had, hbc, hbd, hcd]
      eq_singleton := fun i hi => absurd (h.surjective i) hi
      facet_mem := fun i hi => ?_
      notMem := h.edge_notMem
      subset_union := fun s hs hB => hU ▸ (h.subset_of_pair_subset hs hB).elim
        (fun hs => hs.trans (by simp [Finset.insert_subset_iff]))
        (fun hs => hs.trans (by simp [Finset.insert_subset_iff]))
      faces_iff := fun s => ?_ }
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · convert h.right_mem using 1; ext; simp; grind
    · convert h.left_mem using 1; ext; simp; grind
  rw [h.faces_iff]
  simp only [Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left, ea, eb,
    or_comm (a := s.image φ ⊆ {a, c, d})]

end IsFlip

end ShortProofs.TuraevViroExtended
