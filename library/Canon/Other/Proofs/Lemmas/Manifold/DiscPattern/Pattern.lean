import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Noncrossing

/-!
# The pattern of a cut disc

The points of a cut disc on the edges of a placed complex and the arcs that it leaves on the
triangles make a pattern.

## Main definitions

* `Canon.DiscPattern.IsCutDisc.pattern`: the pattern.

## Main results

* `Canon.DiscPattern.IsCutDisc.countOn_pattern`: its points on a set of edges are the points of
  the disc there.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface TetraComplex

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

/-- Two numbered points are the two ends of an arc on a face. -/
def IsArc (x : V → E) (T' : Finset (Finset E)) (F : Finset V) (y z : Finset V × ℤ) : Prop :=
  ∃ a b : faceVerts x T' F, a.1 = pointOf x T' y ∧ b.1 = pointOf x T' z ∧ a ≠ b ∧
    (faceGraph x T' F).Reachable a b

theorem IsArc.symm {F : Finset V} {y z : Finset V × ℤ} (h : IsArc x T' F y z) :
    IsArc x T' F z y := by
  obtain ⟨a, b, ha, hb, hne, hr⟩ := h
  exact ⟨b, a, hb, ha, hne.symm, hr.symm⟩

open scoped Classical in
/-- The other end of the arc at a numbered point. -/
def arcEnd (K : TetraComplex V) (x : V → E) (T' : Finset (Finset E)) (F : Finset V)
    (y : Finset V × ℤ) : Finset V × ℤ :=
  if h : ∃ z, z ∈ edgePoints K x T' ∧ z.1 ⊆ F ∧ IsArc x T' F y z then h.choose else y

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T') {F : Finset V} {y z : Finset V × ℤ}
include h

/-- Different numbered points are at different places. -/
theorem pointOf_injOn : Set.InjOn (pointOf x T') (edgePoints K x T' : Set (Finset V × ℤ)) := by
  intro y hy z hz e
  obtain ⟨hvy, hky⟩ := pointOf_spec (mem_coe.1 hy)
  obtain ⟨hvz, hkz⟩ := pointOf_spec (mem_coe.1 hz)
  rw [← e] at hvz hkz
  have he : y.1 = z.1 := h.edge_unique (mem_edgePoints.1 (mem_coe.1 hy)).1
    (mem_edgePoints.1 (mem_coe.1 hz)).1 (mem_faceVerts.1 hvy).1 (mem_faceVerts.1 hvy).2
    (mem_faceVerts.1 hvz).2
  rw [he] at hky
  exact Prod.ext he (hky.symm.trans hkz)

omit h in
/-- A numbered point in a face is on its rim. -/
theorem exists_onRim (hy : y ∈ edgePoints K x T') (hyF : y.1 ⊆ F) :
    ∃ a : faceVerts x T' F, a.1 = pointOf x T' y ∧ OnRim x F a := by
  obtain ⟨hv, -⟩ := pointOf_spec hy
  obtain ⟨hvV, hve⟩ := mem_faceVerts.1 hv
  obtain ⟨-, -, -, h2⟩ := K.mem_edges.1 (mem_edgePoints.1 hy).1
  exact ⟨⟨_, mem_faceVerts.2 ⟨hvV, convexHull_mono (Set.image_mono (coe_subset.2 hyF)) hve⟩⟩, rfl,
    y.1, hyF, h2, hve⟩

/-- The arc at a numbered point ends at exactly one other. -/
theorem existsUnique_arc (hF : F ∈ K.triangles) (hy : y ∈ edgePoints K x T') (hyF : y.1 ⊆ F) :
    ∃! z, z ∈ edgePoints K x T' ∧ z.1 ⊆ F ∧ IsArc x T' F y z := by
  obtain ⟨a, ha, har⟩ := exists_onRim hy hyF
  obtain ⟨b, ⟨hba, ⟨e, heF, he2, hbe⟩, hab⟩, huniq⟩ := h.existsUnique_end hF a har
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hF
  have hee : e ∈ K.edges := K.mem_edges.2 ⟨s, hs, heF.trans hFs, he2⟩
  have hbv : b.1 ∈ faceVerts x T' e := mem_faceVerts.2 ⟨(mem_faceVerts.1 b.2).1, hbe⟩
  refine ⟨(e, rank x T' e b), ⟨mem_edgePoints.2 ⟨hee, b, hbv, rfl⟩, heF, a, b, ha,
    (pointOf_mk hK hee hbv).symm, hba.symm, hab⟩, ?_⟩
  rintro z ⟨hz, hzF, a', b', ha', hb', hne, hr⟩
  obtain rfl : a' = a := Subtype.ext (ha'.trans ha.symm)
  obtain ⟨c, hc, hcr⟩ := exists_onRim hz hzF
  obtain rfl : b' = c := Subtype.ext (hb'.trans hc.symm)
  obtain rfl : b' = b := huniq b' ⟨hne.symm, hcr, hr⟩
  exact h.pointOf_injOn (mem_coe.2 hz) (mem_coe.2 (mem_edgePoints.2 ⟨hee, b', hbv, rfl⟩))
    (hb'.symm.trans (pointOf_mk hK hee hbv).symm)

theorem arcEnd_spec (hF : F ∈ K.triangles) (hy : y ∈ edgePoints K x T') (hyF : y.1 ⊆ F) :
    arcEnd K x T' F y ∈ edgePoints K x T' ∧ (arcEnd K x T' F y).1 ⊆ F ∧
      IsArc x T' F y (arcEnd K x T' F y) := by
  classical
  rw [arcEnd, dif_pos (h.existsUnique_arc hF hy hyF).exists]
  exact (h.existsUnique_arc hF hy hyF).exists.choose_spec

/-- The pattern of the points and arcs of a cut disc. -/
def pattern : K.Pattern where
  pts := edgePoints K x T'
  partner := arcEnd K x T'
  mem_edges _ hy := (mem_edgePoints.1 hy).1
  partner_mem _ hF _ hy hyF := (h.arcEnd_spec hF hy hyF).1
  partner_subset _ hF _ hy hyF := (h.arcEnd_spec hF hy hyF).2.1
  partner_partner F hF y hy hyF := by
    obtain ⟨h1, h2, h3⟩ := h.arcEnd_spec hF hy hyF
    exact (h.existsUnique_arc hF h1 h2).unique (h.arcEnd_spec hF h1 h2) ⟨hy, hyF, h3.symm⟩
  partner_ne F hF y hy hyF e := by
    obtain ⟨a, b, ha, hb, hne, -⟩ := (h.arcEnd_spec hF hy hyF).2.2
    exact hne (Subtype.ext (ha.trans (by rw [hb, e])))
  noncrossing F hF y hy hyF z hz hzF hzy hzy' := by
    obtain ⟨h1, h2, a, b, ha, hb, hne, hab⟩ := h.arcEnd_spec hF hy hyF
    obtain ⟨h1', h2', c, d, hc, hd, -, hcd⟩ := h.arcEnd_spec hF hz hzF
    refine h.before_add_eq_zero hF hy h1 hz h1' hyF h2 hzF h2' ha hb hc hd hab hne hcd fun hac =>
      hzy' ((h.existsUnique_arc hF hy hyF).unique ⟨hz, hzF, a, c, ha, hc, ?_, hac⟩
        (h.arcEnd_spec hF hy hyF))
    rintro rfl
    exact hzy (h.pointOf_injOn (mem_coe.2 hz) (mem_coe.2 hy) (hc.symm.trans ha))

open scoped Classical in
/-- The points on a set of edges are the vertices of the disc there. -/
theorem countOn_pattern {m : Finset (Finset V)} (hm : m ⊆ K.edges) :
    h.pattern.countOn m =
      {v ∈ vertices T' | ∃ e ∈ m, v ∈ convexHull ℝ (x '' (e : Set V))}.card := by
  refine card_bij (fun y _ => pointOf x T' y) (fun y hy => ?_) (fun y hy z hz e => ?_)
    fun v hv => ?_
  · obtain ⟨hy, hym⟩ := mem_filter.1 hy
    obtain ⟨hv, -⟩ := pointOf_spec hy
    exact mem_filter.2 ⟨(mem_faceVerts.1 hv).1, y.1, hym, (mem_faceVerts.1 hv).2⟩
  · exact h.pointOf_injOn (mem_coe.2 (mem_filter.1 hy).1) (mem_coe.2 (mem_filter.1 hz).1) e
  · obtain ⟨hv, e, he, hve⟩ := mem_filter.1 hv
    have hvf : v ∈ faceVerts x T' e := mem_faceVerts.2 ⟨hv, hve⟩
    exact ⟨(e, rank x T' e v), mem_filter.2 ⟨mem_edgePoints.2 ⟨hm he, v, hvf, rfl⟩, he⟩,
      pointOf_mk hK (hm he) hvf⟩

end IsCutDisc

end Canon.DiscPattern
