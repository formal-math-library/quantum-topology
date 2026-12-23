import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingWord
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Cusp
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideEnds

/-!
# Walking round one corner of an ideal triangulation

From a boundary side one can walk round a vertex at one of its ends, turning the same way in every
face. In the covering that records the word of crossed edges the cusp at this vertex consists of
the sheets along this walk. So a path through the faces that joins two boundary edges at one cusp
turns the same way in every face.

## Main results

* `Canon.IdealTriangulation.exists_cornerWalk_of_cuspMk_eq`
* `Canon.IdealTriangulation.CrossesAlong.eq_cornerExit`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The vertex round which one turns in the direction `d` after entering through a side: its end
for `true`, its start for `false`. -/
def cornerVertex {n : ℕ} (d : Bool) (s : Fin n × Fin 3) : Fin 3 := if d then s.2 + 1 else s.2

/-- The side through which one leaves a face turning in the direction `d`. -/
def cornerExit {n : ℕ} (d : Bool) (s : Fin n × Fin 3) : Fin n × Fin 3 :=
  (s.1, if d then s.2 + 1 else s.2 + 2)

lemma cornerExit_ne {n : ℕ} (d : Bool) (s : Fin n × Fin 3) : cornerExit d s ≠ s := by
  obtain ⟨f, k⟩ := s
  intro h
  cases d <;> simp [cornerExit] at h

/-- From the side `s` one crosses the sides `H`, turning in every face in the direction `d`, and
enters a face through the last side. -/
inductive CornerWalk (d : Bool) : Fin T.numFaces × Fin 3 → List (Fin T.numFaces × Fin 3) →
    Fin T.numFaces × Fin 3 → Prop
  | refl (s) : CornerWalk d s [] s
  | cross {s s' H t} : T.side s'.1 s'.2 = T.side (cornerExit d s).1 (cornerExit d s).2 →
      s' ≠ cornerExit d s → CornerWalk d s' H t → CornerWalk d s (cornerExit d s :: H) t

namespace CornerWalk

variable {T} {d : Bool} {s t u : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}

/-- A walk can be continued by one face. -/
lemma snoc (h : T.CornerWalk d s H t)
    (he : T.side u.1 u.2 = T.side (cornerExit d t).1 (cornerExit d t).2)
    (hne : u ≠ cornerExit d t) : T.CornerWalk d s (H ++ [cornerExit d t]) u := by
  induction h with
  | refl => exact .cross he hne (.refl _)
  | cross he' hne' _ ih => exact .cross he' hne' (ih he hne)

/-- A walk is trivial or has a last step. -/
lemma eq_nil_or_snoc (h : T.CornerWalk d s H t) :
    (H = [] ∧ t = s) ∨ ∃ H' t', T.CornerWalk d s H' t' ∧ H = H' ++ [cornerExit d t'] ∧
      T.side t.1 t.2 = T.side (cornerExit d t').1 (cornerExit d t').2 ∧ t ≠ cornerExit d t' := by
  induction h with
  | refl s => exact .inl ⟨rfl, rfl⟩
  | @cross s s' H t he hne _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨H', t', h', rfl, he', hne'⟩
    · exact .inr ⟨[], s, .refl s, rfl, he, hne⟩
    · exact .inr ⟨_, t', .cross he hne h', rfl, he', hne'⟩

/-- A walk round a corner is a path through the faces. -/
lemma crossesTo (h : T.CornerWalk d s H t) :
    T.CrossesTo (fun _ => 1) s H (cornerExit d t) := by
  induction h with
  | refl s => exact .last rfl (cornerExit_ne d s).symm Nat.one_pos
  | @cross s s' H t he hne _ ih =>
    exact .cross rfl (cornerExit_ne d s).symm Nat.one_pos he hne ih

end CornerWalk

variable {T} {d : Bool}

/-- Corners at one end of one side are equal. -/
lemma eq_of_sideEnd_eq {f : Fin T.numFaces} {k m n : Fin 3} (hm : m = k ∨ m = k + 1)
    (hn : n = k ∨ n = k + 1) (h : T.sideEnd f k m = T.sideEnd f k n) : m = n := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> first | rfl |
    (exfalso; rw [sideEnd_succ] at h; rcases T.sideEnd_eq_zero_or_one f _ _ with e | e <;>
      rw [e] at h <;> norm_num at h)

/-- Turning round a vertex across an edge keeps the end of the edge. -/
lemma sideEnd_cornerExit {s t : Fin T.numFaces × Fin 3}
    (he : T.side t.1 t.2 = T.side (cornerExit d s).1 (cornerExit d s).2)
    (hne : t ≠ cornerExit d s) :
    T.sideEnd (cornerExit d s).1 (cornerExit d s).2 (cornerVertex d s) =
      T.sideEnd t.1 t.2 (cornerVertex d t) := by
  cases d
  · have h : (cornerExit false s).2 + 1 = cornerVertex false s :=
      (show ∀ k : Fin 3, k + 2 + 1 = k by decide) s.2
    rw [← h]
    exact (T.sideEnd_eq_of_side_eq hne he).symm
  · exact T.sideEnd_eq_of_side_eq hne.symm he.symm

/-- A vertex is at an end of both sides that one turns between. -/
lemma cornerVertex_mem {n : ℕ} (d : Bool) (s : Fin n × Fin 3) :
    (cornerVertex d s = s.2 ∨ cornerVertex d s = s.2 + 1) ∧
      (cornerVertex d s = (cornerExit d s).2 ∨ cornerVertex d s = (cornerExit d s).2 + 1) ∧
      ∀ k, (cornerVertex d s = k ∨ cornerVertex d s = k + 1) →
        k = s.2 ∨ k = (cornerExit d s).2 := by
  obtain ⟨f, k⟩ := s
  cases d <;> simp only [cornerVertex, cornerExit, Bool.false_eq_true, if_false, if_true] <;>
    revert k <;> decide

variable (T) in
/-- A sheet over a corner lies on the walk from the side `s` round its vertex, starting on the
sheet `x`. -/
def OnCornerWalk (d : Bool) (s : Fin T.numFaces × Fin 3) (x : FreeGroup (Fin T.numEdges))
    (p : (Fin T.numFaces × Fin 3) × FreeGroup (Fin T.numEdges)) : Prop :=
  ∃ H u, T.CornerWalk d s H u ∧ p.1 = (u.1, cornerVertex d u) ∧ p.2 = T.sidesWord H * x

lemma OnCornerWalk.of_cuspRel {s : Fin T.numFaces × Fin 3}
    (hs : (T.edge (T.side s.1 s.2)).IsBoundary) {x : FreeGroup (Fin T.numEdges)}
    {p q : (Fin T.numFaces × Fin 3) × FreeGroup (Fin T.numEdges)}
    (hp : T.OnCornerWalk d s x p) (h : T.CuspRel T.freeSheets p q) :
    T.OnCornerWalk d s x q := by
  obtain ⟨⟨g, m⟩, b⟩ := q
  obtain ⟨⟨f, n⟩, a⟩ := p
  obtain ⟨H, u, hw, hp1, rfl : a = _⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1
  obtain ⟨k, l, hk, hl, hside, hend, hsheet⟩ := h
  dsimp only at hk hl hside hend hsheet
  replace hsheet : b = (T.sideWeight (g, l))⁻¹ * (T.sideWeight (u.1, k) * (T.sidesWord H * x)) :=
    eq_inv_mul_of_mul_eq hsheet.symm
  by_cases hsame : ((g, l) : Fin T.numFaces × Fin 3) = (u.1, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
    obtain rfl := eq_of_sideEnd_eq hl hk hend.symm
    exact ⟨H, u, hw, rfl, by rw [hsheet, inv_mul_cancel_left]⟩
  rcases (cornerVertex_mem d u).2.2 k hk with rfl | rfl
  · -- backwards
    rcases hw.eq_nil_or_snoc with ⟨rfl, rfl⟩ | ⟨H', u', hw', rfl, he, hne⟩
    · obtain ⟨r, hr⟩ := ncard_eq_one.1 ((T.gluing_isBoundaryEdge_iff _).2 hs)
      exact absurd ((hr.subset (show ((g, l) : Fin T.numFaces × Fin 3) ∈
        T.gluing.incidences (T.side u.1 u.2) from hside.symm) : (g, l) = r).trans
          (hr.subset (show u ∈ T.gluing.incidences (T.side u.1 u.2) from rfl) : u = r).symm) hsame
    · have hgl : ((g, l) : Fin T.numFaces × Fin 3) = cornerExit d u' :=
        (T.eq_or_eq_of_sides_eq hne he (hside.symm.trans he)).resolve_left hsame
      have hg : g = u'.1 := congrArg Prod.fst hgl
      have hl' : l = (cornerExit d u').2 := congrArg Prod.snd hgl
      refine ⟨H', u', hw', Prod.ext hg ?_, ?_⟩
      · subst hg hl'
        exact eq_of_sideEnd_eq hl (cornerVertex_mem d u').2.1
          (hend.symm.trans (sideEnd_cornerExit he hne).symm)
      · show b = _
        rw [hsheet, hgl, sidesWord, sidesWord, List.reverse_append, List.map_append,
          List.reverse_singleton, List.map_singleton, ← FreeGroup.mul_mk,
          ← T.inv_sideWeight_mul_sideWeight hne he]
        group
  · -- forwards
    have he : T.side g l = T.side (cornerExit d u).1 (cornerExit d u).2 := hside.symm
    refine ⟨_, (g, l), hw.snoc (u := (g, l)) he hsame, Prod.ext rfl ?_, ?_⟩
    · exact eq_of_sideEnd_eq hl (cornerVertex_mem d (g, l)).1
        (hend.symm.trans (sideEnd_cornerExit (t := (g, l)) he hsame))
    · show b = _
      rw [hsheet, sidesWord, sidesWord, List.reverse_append, List.map_append,
        List.reverse_singleton, List.map_singleton, ← FreeGroup.mul_mk,
        ← T.inv_sideWeight_mul_sideWeight (h := cornerExit d u) (s := (g, l)) hsame he]
      simp [mul_assoc, cornerExit]

/-- **The cusp of a corner beside a boundary side consists of the sheets along the walk round
it.** -/
theorem exists_cornerWalk_of_cuspMk_eq {s : Fin T.numFaces × Fin 3}
    (hs : (T.edge (T.side s.1 s.2)).IsBoundary) {g : Fin T.numFaces} {n : Fin 3}
    {x y : FreeGroup (Fin T.numEdges)}
    (h : T.cuspMk T.freeSheets g n y = T.cuspMk T.freeSheets s.1 (cornerVertex d s) x) :
    ∃ H u, T.CornerWalk d s H u ∧ u.1 = g ∧ cornerVertex d u = n ∧ y = T.sidesWord H * x := by
  have hsymm : ∀ {p q}, T.CuspRel T.freeSheets p q → T.CuspRel T.freeSheets q p :=
    fun ⟨k, l, a, b, c, e, f⟩ => ⟨l, k, b, a, c.symm, e.symm, f.symm⟩
  have key : ∀ {p q}, Relation.EqvGen (T.CuspRel T.freeSheets) p q →
      (T.OnCornerWalk d s x p ↔ T.OnCornerWalk d s x q) := fun h => by
    induction h with
    | rel _ _ hr => exact ⟨fun hp => hp.of_cuspRel hs hr, fun hq => hq.of_cuspRel hs (hsymm hr)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  obtain ⟨H, u, hw, hu, hy⟩ := (key (Quot.eqvGen_exact h)).2
    ⟨[], s, .refl s, rfl, by simp [sidesWord, ← FreeGroup.one_eq_mk]⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hu
  exact ⟨H, u, hw, h1.symm, h2.symm, hy⟩

/-- The sectors of different sides are disjoint. -/
lemma eq_of_mem_sector {f g : Fin T.numFaces} {k l : Fin 3} {x : S.carrier}
    (hx : x ∈ T.face f '' stdTriangleSector k) (hx' : x ∈ T.face g '' stdTriangleSector l) :
    ((f, k) : Fin T.numFaces × Fin 3) = (g, l) := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, e⟩ := hx'
  obtain ⟨rfl, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hz.1 e
  rw [stdTriangleSector_inj hz (stdTriangleSector_subset_closedSector l hw)]

/-- **A path through the faces along a walk round a corner turns the same way in every face.** -/
theorem CrossesAlong.eq_cornerExit {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ}
    {s t u : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}
    (hc : T.CrossesAlong γ c a s H e t) (hw : T.CornerWalk d s H u)
    (hn : cornerVertex d u = t.2 ∨ cornerVertex d u = t.2 + 1)
    {x y : ℝ} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ e) (hsx : γ x ∈ T.skeleton)
    (hsy : γ y ∈ T.skeleton) (hoff : ∀ z ∈ Ioo x y, γ z ∉ T.skeleton)
    {f g : Fin T.numFaces} {m n : Fin 3}
    (hm : ∀ᶠ z in 𝓝[>] x, γ z ∈ T.face f '' stdTriangleSector m)
    (hn' : ∀ᶠ z in 𝓝[<] y, γ z ∈ T.face g '' stdTriangleSector n) :
    (g, n) = cornerExit d (f, m) := by
  have first : ∀ {a b : ℝ} {s h : Fin T.numFaces × Fin 3}, T.TurnsAcross γ a b s h → x = a →
      y ≤ b → ((f, m) : Fin T.numFaces × Fin 3) = s ∧ (g, n) = h := fun {a b s h} hr hxa hyb => by
    subst hxa
    obtain rfl : y = b := hyb.antisymm (not_lt.1 fun hyb' =>
      (T.disjoint_openFace_skeleton s.1).notMem_of_mem_left (hr.mapsTo ⟨hxy, hyb'⟩) hsy)
    obtain ⟨z, h1, h2⟩ := (hm.and hr.left_sector).exists
    obtain ⟨z', h1', h2'⟩ := (hn'.and hr.right_sector).exists
    exact ⟨eq_of_mem_sector h1 h2, eq_of_mem_sector h1' h2'⟩
  induction hc generalizing u with
  | @last a e s t hr =>
    cases hw
    obtain rfl : x = a := le_antisymm (not_lt.1 fun h =>
      (T.disjoint_openFace_skeleton s.1).notMem_of_mem_left
        (hr.mapsTo ⟨h, hxy.trans_le hy⟩) hsx) hx
    obtain ⟨h1, h2⟩ := first hr rfl hy
    rw [h1, h2]
    have ht : t.2 = (cornerExit d s).2 := ((cornerVertex_mem d s).2.2 t.2 hn).resolve_left
      fun e => hr.ne (Prod.ext hr.fst_eq e.symm)
    exact Prod.ext hr.fst_eq.symm ht
  | @cross a b e s h s' H t hr hpos he hne hc ih =>
    cases hw with
    | @cross _ s'' _ _ he' hne' hw' =>
      obtain rfl : s'' = s' := ((T.eq_or_eq_of_sides_eq hne he he').resolve_right hne')
      by_cases hxb : b ≤ x
      · exact ih hw' hn hxb hy
      have hxa : x = a := le_antisymm (not_lt.1 fun hax =>
        (T.disjoint_openFace_skeleton s.1).notMem_of_mem_left
          (hr.mapsTo ⟨hax, not_le.1 hxb⟩) hsx) hx
      have hyb : y ≤ b := not_lt.1 fun hby => hoff b ⟨not_le.1 hxb, hby⟩
        (.inr (mem_iUnion.2 ⟨_, hr.right_mem⟩))
      obtain ⟨h1, h2⟩ := first hr hxa hyb
      rw [h1, h2]

end Canon.IdealTriangulation

end
