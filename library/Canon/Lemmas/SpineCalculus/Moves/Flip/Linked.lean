/-
Bistellar flips of linked triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Edges

/-!
# Flips of linked triangulations

A flip that removes no edge of the link gives a linked triangulation with the same link as a set
of points: its link edges are those with the points of an old one. A vertex is free when it is off
the link, so the free vertices change only by the vertex that a 1–4 move adds or a 4–1 move
deletes.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FlipSite`: a patch at which a linked triangulation is flipped.
* `SpineCalculus.LinkedTriangulation.FlipSite.flip`: the linked triangulation after the flip.
* `SpineCalculus.LinkedTriangulation.FlipSite.flipEdge`: the edge after the flip of a surviving
  edge.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.carrier_flip`: the link stays where it was.
* `SpineCalculus.LinkedTriangulation.FlipSite.isFree_flip_iff`,
  `SpineCalculus.LinkedTriangulation.FlipSite.isFree_flip_iff_of_card_eq_one`: the free vertices.
-/

noncomputable section

open Finset Equiv TuraevViro QuantumHyperbolic

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] (X : LinkedTriangulation M)

/-- A vertex is free exactly when it is off the link. -/
theorem isFree_iff_notMem_carrier {p : M} :
    X.IsFree p ↔ (∃ t a, cornerPoint X.quasiRegular t a = p) ∧ p ∉ X.carrier := by
  refine and_congr_right fun ⟨t, a, h⟩ => ?_
  subst h
  simp only [carrier, Set.mem_iUnion, cornerPoint_mem_edgeSet_iff, exists_prop, not_exists, not_and]

/-- A patch at which a linked triangulation is flipped: the apexes of two old tetrahedra differ,
and the link has no edge that is removed. -/
structure FlipSite (P : Finset (Fin 5)) extends Flip.Patch X.tri P where
  /-- There is an old tetrahedron. -/
  nonempty : P.Nonempty
  /-- There is a new tetrahedron. -/
  nonempty_compl : Pᶜ.Nonempty
  /-- The two apexes of a 2–3 move differ. -/
  apex_ne : P.card = 2 → ∀ p q : ↥P, p ≠ q →
    corner X.tri X.quasiRegular.1 (tet p) (Flip.place p (order p) q) ≠
      corner X.tri X.quasiRegular.1 (tet q) (Flip.place q (order q) p)
  /-- A removed edge is not in the link. -/
  notMem : ∀ e ∈ X.linkEdges, ¬ toPatch.Removed e

namespace FlipSite

variable [T2Space M] {X} {P : Finset (Fin 5)} (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4))

/-- The triangulation after the flip at a site. -/
@[reducible]
def flipTri : GluedTetrahedra M :=
  s.toPatch.flipped ord X.quasiRegular.1 s.nonempty s.nonempty_compl

/-- The triangulation after the flip is quasi-regular. -/
theorem isQuasiRegular_flipTri : (s.flipTri ord).IsQuasiRegular :=
  s.toPatch.isQuasiRegular_flipped ord s.nonempty s.nonempty_compl X.quasiRegular s.apex_ne

/-- An edge that is not removed survives with its points. -/
theorem exists_edgeSet_eq {e : X.tri.Edge} (h : ¬ s.toPatch.Removed e) :
    ∃ e', (s.flipTri ord).edgeSet e' = X.tri.edgeSet e :=
  s.toPatch.exists_edgeSet_flipped_eq ord _ _ _ h

/-- A corner of a kept tetrahedron is the old one. -/
theorem cornerPoint_inl (t : {t : X.tri.Tet // t ∉ Set.range s.tet}) (a : Fin 4) :
    cornerPoint (s.isQuasiRegular_flipTri ord) (.inl t) a = cornerPoint X.quasiRegular t a :=
  rfl

/-- A corner of a new tetrahedron is the old corner with its name. -/
theorem cornerPoint_inr (q : ↥Pᶜ) (a : Fin 4) (p : ↥P)
    (h : (p : Fin 5) ≠ Flip.name q (ord q) a) :
    cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) a =
      cornerPoint X.quasiRegular (s.tet p) (Flip.place p (s.order p) (Flip.name q (ord q) a)) :=
  s.toPatch.corner_flipped_inr ord X.quasiRegular.1 s.nonempty s.nonempty_compl q a p h

/-- A vertex after the flip is an old vertex or the barycentre of a single old tetrahedron. -/
theorem exists_cornerPoint_or_centre (u : (s.flipTri ord).Tet) (a : Fin 4) :
    (∃ t b, cornerPoint X.quasiRegular t b = cornerPoint (s.isQuasiRegular_flipTri ord) u a) ∨
      P.card = 1 ∧ ∀ p : ↥P, cornerPoint (s.isQuasiRegular_flipTri ord) u a =
        point X.tri X.quasiRegular.1 (s.tet p) stdSimplex.barycenter := by
  rcases u with t | q
  · exact Or.inl ⟨_, a, (s.cornerPoint_inl ord t a).symm⟩
  by_cases h : ∃ p : ↥P, (p : Fin 5) ≠ Flip.name q (ord q) a
  · obtain ⟨p, hp⟩ := h
    exact Or.inl ⟨_, _, (s.cornerPoint_inr ord q a p hp).symm⟩
  push Not at h
  obtain ⟨p₀, hp₀⟩ := s.nonempty
  have hP : P = {Flip.name q (ord q) a} := eq_singleton_iff_unique_mem.2
    ⟨h ⟨p₀, hp₀⟩ ▸ hp₀, fun v hv => h ⟨v, hv⟩⟩
  exact Or.inr ⟨by rw [hP, card_singleton], fun p =>
    s.toPatch.corner_flipped_centre ord _ _ _ q a p (by rw [h p]; exact hP) (h p).symm⟩

/-- An old vertex is a vertex after the flip, unless it is inside four old tetrahedra. -/
theorem exists_cornerPoint_flip (hc : Pᶜ.card ≠ 1) (t : X.tri.Tet) (b : Fin 4) :
    ∃ u a, cornerPoint (s.isQuasiRegular_flipTri ord) u a = cornerPoint X.quasiRegular t b := by
  by_cases ht : t ∈ Set.range s.tet
  · obtain ⟨p, rfl⟩ := ht
    obtain ⟨q, hq, hqv⟩ : ∃ q ∈ Pᶜ, q ≠ Flip.name p (s.order p) b :=
      exists_mem_ne (by have := card_pos.2 s.nonempty_compl; omega) _
    refine ⟨.inr ⟨q, hq⟩, Flip.place q (ord ⟨q, hq⟩) (Flip.name p (s.order p) b), ?_⟩
    rw [s.cornerPoint_inr ord _ _ p] <;> rw [Flip.name_place _ hqv.symm]
    · rw [Flip.place_name]
    · exact (Flip.name_ne _ _ _).symm
  · exact ⟨.inl ⟨t, ht⟩, b, rfl⟩

omit [T2Space M] in
/-- The barycentre of an old tetrahedron is on no edge. -/
theorem centre_notMem_edgeSet (t : X.tri.Tet) (e : X.tri.Edge) :
    point X.tri X.quasiRegular.1 t stdSimplex.barycenter ∉ X.tri.edgeSet e := by
  classical
  refine notMem_edgeSet (x := simplexPoint X.quasiRegular t stdSimplex.barycenter) ?_ e
  show 2 < (univ.filter fun c => (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 c ≠ 0).card
  rw [Finset.filter_true_of_mem fun c _ => show
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 c ≠ 0 from
      inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  decide

/-- A vertex after the flip is an end of a surviving edge exactly when it was one before. -/
theorem mem_edgeEnds_iff {e' : (s.flipTri ord).Edge} {e : X.tri.Edge}
    (h : (s.flipTri ord).edgeSet e' = X.tri.edgeSet e) (u : (s.flipTri ord).Tet) (a : Fin 4) :
    cornerPoint (s.isQuasiRegular_flipTri ord) u a ∈ edgeEnds (s.isQuasiRegular_flipTri ord) e' ↔
      cornerPoint (s.isQuasiRegular_flipTri ord) u a ∈ edgeEnds X.quasiRegular e := by
  rw [← cornerPoint_mem_edgeSet_iff, h]
  rcases s.exists_cornerPoint_or_centre ord u a with ⟨t, b, htb⟩ | ⟨hP, hc⟩
  · rw [← htb, cornerPoint_mem_edgeSet_iff]
  · obtain ⟨p, hp⟩ := s.nonempty
    refine iff_of_false ?_ ?_
    · rw [hc ⟨p, hp⟩]
      exact centre_notMem_edgeSet _ e
    · intro hm
      rw [hc ⟨p, hp⟩] at hm
      obtain ⟨t, i, j, hij, rfl⟩ := exists_edgeOf_eq e
      have hmem : ∀ c, c = i ∨ c = j → point X.tri X.quasiRegular.1 (s.tet ⟨p, hp⟩)
          stdSimplex.barycenter ≠ cornerPoint X.quasiRegular t c := fun c hc' he => by
        refine centre_notMem_edgeSet (s.tet ⟨p, hp⟩) (edgeOf X.tri t i j) ?_
        rw [he, cornerPoint_mem_edgeSet_iff, edgeEnds_edgeOf _ hij, Sym2.mem_iff]
        exact hc'.imp (congrArg _) (congrArg _)
      rw [edgeEnds_edgeOf _ hij, Sym2.mem_iff] at hm
      exact hm.elim (hmem i (Or.inl rfl)) (hmem j (Or.inr rfl))

/-- The linked triangulation after the flip at a site. -/
@[reducible]
def flip : LinkedTriangulation M where
  tri := s.flipTri ord
  quasiRegular := s.isQuasiRegular_flipTri ord
  linkEdges := {e' | (s.flipTri ord).edgeSet e' ∈ X.tri.edgeSet '' X.linkEdges}
  ncard_ends u a := by
    set m := cornerPoint (s.isQuasiRegular_flipTri ord) u a with hm
    have key : (s.flipTri ord).edgeSet '' {e' | (s.flipTri ord).edgeSet e' ∈
          X.tri.edgeSet '' X.linkEdges ∧ m ∈ edgeEnds (s.isQuasiRegular_flipTri ord) e'} =
        X.tri.edgeSet '' {e ∈ X.linkEdges | m ∈ edgeEnds X.quasiRegular e} := by
      ext S
      constructor
      · rintro ⟨e', ⟨⟨e, he, h⟩, hme⟩, rfl⟩
        exact ⟨e, ⟨he, (s.mem_edgeEnds_iff ord h.symm u a).1 hme⟩, h⟩
      · rintro ⟨e, ⟨he, hme⟩, rfl⟩
        obtain ⟨e', h⟩ := s.exists_edgeSet_eq ord (s.notMem e he)
        exact ⟨e', ⟨⟨e, he, h.symm⟩, (s.mem_edgeEnds_iff ord h u a).2 hme⟩, h⟩
    have h := congrArg Set.ncard key
    rw [Set.ncard_image_of_injective _ (edgeSet_injective (s.isQuasiRegular_flipTri ord).1),
      Set.ncard_image_of_injective _ (edgeSet_injective X.quasiRegular.1)] at h
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [h]
    rcases s.exists_cornerPoint_or_centre ord u a with ⟨t, b, htb⟩ | ⟨-, hc⟩
    · rw [hm, ← htb]
      exact X.ncard_ends t b
    · obtain ⟨p, hp⟩ := s.nonempty
      refine Or.inr ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 ?_))
      rintro e ⟨he, hme⟩
      obtain ⟨e', h'⟩ := s.exists_edgeSet_eq ord (s.notMem e he)
      have hmem := (cornerPoint_mem_edgeSet_iff (s.isQuasiRegular_flipTri ord) u a e').2
        ((s.mem_edgeEnds_iff ord h' u a).2 hme)
      rw [h', hc ⟨p, hp⟩] at hmem
      exact centre_notMem_edgeSet _ e hmem
  nonempty := by
    obtain ⟨e, he⟩ := X.nonempty
    obtain ⟨e', h⟩ := s.exists_edgeSet_eq ord (s.notMem e he)
    exact ⟨e', e, he, h.symm⟩

/-- An edge with the points of an old one is a link edge exactly when that one was. -/
theorem mem_linkEdges_flip_iff {e' : (s.flipTri ord).Edge} {e : X.tri.Edge}
    (h : (s.flipTri ord).edgeSet e' = X.tri.edgeSet e) :
    e' ∈ (s.flip ord).linkEdges ↔ e ∈ X.linkEdges :=
  ⟨fun ⟨_, he₀, h₀⟩ => edgeSet_injective X.quasiRegular.1 (h₀.trans h) ▸ he₀,
    fun he => ⟨e, he, h.symm⟩⟩

/-- A new edge, whose ends take up all of `P`, is not in the link. -/
theorem edgeOf_notMem_linkEdges_flip (q : ↥Pᶜ) {v w : Fin 5} (hvw : v ≠ w)
    (hvq : v ≠ (q : Fin 5)) (hwq : w ≠ (q : Fin 5)) (hsub : P ⊆ {v, w}) :
    edgeOf (s.flipTri ord) (.inr q) (Flip.place q (ord q) v) (Flip.place q (ord q) w) ∉
      (s.flip ord).linkEdges := fun ⟨e, _, h⟩ =>
  s.toPatch.edgeSet_flipped_ne ord _ _ _ q hvw hvq hwq hsub e h.symm

/-- A flip leaves the link where it was. -/
theorem carrier_flip : (s.flip ord).carrier = X.carrier := by
  ext x
  simp only [carrier, Set.mem_iUnion]
  constructor
  · rintro ⟨e', ⟨e, he, h⟩, hx⟩
    exact ⟨e, he, h.symm ▸ hx⟩
  · rintro ⟨e, he, hx⟩
    obtain ⟨e', h⟩ := s.exists_edgeSet_eq ord (s.notMem e he)
    exact ⟨e', ⟨e, he, h.symm⟩, h.symm ▸ hx⟩

/-- A 2–3 or 3–2 move keeps every free vertex and makes no other. -/
theorem isFree_flip_iff (h₁ : P.card ≠ 1) (h₄ : Pᶜ.card ≠ 1) (m : M) :
    (s.flip ord).IsFree m ↔ X.IsFree m := by
  rw [isFree_iff_notMem_carrier, isFree_iff_notMem_carrier, carrier_flip]
  refine and_congr_left fun _ => ⟨fun ⟨u, a, h⟩ => ?_, fun ⟨t, b, h⟩ => ?_⟩
  · obtain ⟨t, b, h'⟩ := (s.exists_cornerPoint_or_centre ord u a).resolve_right fun h' => h₁ h'.1
    exact ⟨t, b, h'.trans h⟩
  · obtain ⟨u, a, h'⟩ := s.exists_cornerPoint_flip ord h₄ t b
    exact ⟨u, a, h'.trans h⟩

/-- A 2–3 or 3–2 move keeps the level. -/
theorem level_flip (h₁ : P.card ≠ 1) (h₄ : Pᶜ.card ≠ 1) : (s.flip ord).level = X.level :=
  congrArg Set.ncard (Set.ext fun m => s.isFree_flip_iff ord h₁ h₄ m)

/-- A 1–4 move adds the barycentre of its tetrahedron as a free vertex. -/
theorem isFree_flip_iff_of_card_eq_one (h₁ : P.card = 1) (p : ↥P) (m : M) :
    (s.flip ord).IsFree m ↔
      X.IsFree m ∨ m = point X.tri X.quasiRegular.1 (s.tet p) stdSimplex.barycenter := by
  have hc : Pᶜ.card ≠ 1 := by rw [card_compl, h₁]; simp
  simp only [isFree_iff_notMem_carrier, carrier_flip]
  constructor
  · rintro ⟨⟨u, a, rfl⟩, hm⟩
    rcases s.exists_cornerPoint_or_centre ord u a with ⟨t, b, h⟩ | ⟨-, h⟩
    · exact Or.inl ⟨⟨t, b, h⟩, hm⟩
    · exact Or.inr (h p)
  · rintro (⟨⟨t, b, rfl⟩, hm⟩ | rfl)
    · exact ⟨s.exists_cornerPoint_flip ord hc t b, hm⟩
    · obtain ⟨q, hq⟩ := s.nonempty_compl
      have hqp : (q : Fin 5) ≠ p := fun h => mem_compl.1 hq (h ▸ p.2)
      refine ⟨⟨.inr ⟨q, hq⟩, Flip.place q (ord ⟨q, hq⟩) p,
        s.toPatch.corner_flipped_centre ord _ _ _ ⟨q, hq⟩ _ p ?_ (Flip.name_place _ hqp.symm)⟩, ?_⟩
      · obtain ⟨v, hv⟩ := card_eq_one.1 h₁
        have hpv : (p : Fin 5) = v := mem_singleton.1 (hv ▸ p.2)
        rw [hpv]
        exact hv
      · simp only [carrier, Set.mem_iUnion, not_exists]
        exact fun e _ => centre_notMem_edgeSet _ e

open Classical in
/-- The edge after the flip with the points of a given edge, if that one survives. -/
def flipEdge (e : X.tri.Edge) : (s.flipTri ord).Edge :=
  if h : ∃ e', (s.flipTri ord).edgeSet e' = X.tri.edgeSet e then h.choose
  else edgeOf _ (.inr ⟨_, s.nonempty_compl.choose_spec⟩) 0 1

/-- A surviving edge keeps its points. -/
theorem edgeSet_flipEdge {e : X.tri.Edge} (h : ¬ s.toPatch.Removed e) :
    (s.flipTri ord).edgeSet (s.flipEdge ord e) = X.tri.edgeSet e := by
  rw [flipEdge, dif_pos (s.exists_edgeSet_eq ord h)]
  exact (s.exists_edgeSet_eq ord h).choose_spec

/-- The surviving edges stay different. -/
theorem injOn_flipEdge : Set.InjOn (s.flipEdge ord) {e | s.toPatch.Removed e}ᶜ :=
  fun e he e' he' h => edgeSet_injective X.quasiRegular.1 (by
    rw [← s.edgeSet_flipEdge ord he, h, s.edgeSet_flipEdge ord he'])

/-- A surviving edge keeps its ends. -/
theorem edgeEnds_flipEdge {e : X.tri.Edge} (h : ¬ s.toPatch.Removed e) :
    edgeEnds (s.flip ord).quasiRegular (s.flipEdge ord e) = edgeEnds X.quasiRegular e := by
  have hiff := s.mem_edgeEnds_iff ord (s.edgeSet_flipEdge ord h)
  obtain ⟨u, a, b, hab, hu⟩ := exists_edgeOf_eq (s.flipEdge ord e)
  have h2 := edgeEnds_edgeOf (s.isQuasiRegular_flipTri ord) (t := u) hab
  rw [hu] at h2
  have ha := (hiff u a).1 (h2 ▸ Sym2.mem_mk_left _ _)
  have hb := (hiff u b).1 (h2 ▸ Sym2.mem_mk_right _ _)
  refine h2.trans ((Sym2.mem_and_mem_iff ?_).1 ⟨ha, hb⟩).symm
  exact (cornerPoint_injective _ u).ne hab

/-- The link edges after the flip are the images of the old ones. -/
theorem linkEdges_flip_eq : (s.flip ord).linkEdges = s.flipEdge ord '' X.linkEdges := by
  ext e'
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, edgeSet_injective (s.isQuasiRegular_flipTri ord).1
      ((s.edgeSet_flipEdge ord (s.notMem e he)).trans h)⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, (s.edgeSet_flipEdge ord (s.notMem e he)).symm⟩

end FlipSite

end SpineCalculus.LinkedTriangulation

end
