/-
When a triangulated surface with marked vertices has a closure by discs.
-/
import Canon.Lemmas.TuraevViro.Proofs.DiscClosure.Boundary
import Canon.Lemmas.TuraevViro.Proofs.DiscClosure.Coherent
import Canon.Lemmas.TuraevViro.Proofs.DiscClosure.Orientation

/-!
# When a triangulated surface with marked vertices has a closure by discs

`TuraevViro.DiscClosure K P v` is the cell decomposition of the closed surface that arises when
discs are glued to the boundary circles of a triangulated oriented surface `K` with the marked
vertices `v`.  It exists exactly when `K` is such a surface, and there is only one
(`ShortProofs.TuraevViro.subsingleton_discClosure`).

## Main results

* `TuraevViro.DiscClosure.nonempty_iff`: a closure by discs exists if and only if `K` is a
  triangulation of an oriented surface with boundary by all the vertices, `P` holds the positive
  ones of the increasing triangles, and `v` lists one vertex on every boundary circle.
-/

noncomputable section

namespace TuraevViro.DiscClosure

open PreAbstractSimplicialComplex Finset Geometry.SimplicialComplex Surfaces
open Published2.Pseudomanifold (boundary)

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P Q : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- A closure by discs depends on the positive triples only through the increasing triangles. -/
def congr (S : DiscClosure K P v)
    (h : ∀ t : K.OrdTriangle, ![t.1.1, t.1.2.1, t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ Q) :
    DiscClosure K Q v where
  rot := S.rot
  face := S.face
  discBase := S.discBase
  vert_surjective := S.vert_surjective
  card_le_three := S.card_le_three
  vert_eq_iff := S.vert_eq_iff
  face_eq_iff := S.face_eq_iff
  face_side t := by
    classical
    rw [← S.face_side t]
    simp only [h t]
  next_side t i := by
    classical
    have := S.next_side t i
    simp only [h t] at this
    exact this
  face_discBase := S.face_discBase
  vert_discBase := S.vert_discBase
  disc_vertex_inj := S.disc_vertex_inj
  disc_opposite := S.disc_opposite

variable {ω : (onFinsupp (𝕜 := ℝ) K).Orientation 2} (h : IsCoherent K (positive ω))

/-- An edge of the boundary, with its end points in the boundary. -/
theorem singleton_mem_boundary_of_pair {x y : Fin n} (hxy : {x, y} ∈ boundary K 2) :
    {x} ∈ boundary K 2 :=
  ((boundary K 2).isRelLowerSet_faces hxy).2
    (singleton_subset_iff.2 (mem_insert_self _ _)) (singleton_nonempty _)

include h in
/-- A free dart starts at every vertex of the boundary. -/
theorem exists_isFree {x : Fin n} (hx : {x} ∈ boundary K 2) :
    ∃ d : K.Dart, IsFree (positive ω) d ∧ d.1.1 = x := by
  obtain ⟨-, t, ht, hxt, ht2, hu⟩ := hx
  obtain ⟨y, hy, rfl⟩ := exists_eq_insert_iff.2 ⟨hxt, by rw [ht2, card_singleton]⟩
  let d : K.Dart := ⟨(y, x), notMem_singleton.1 hy, ht⟩
  obtain hd | hd := isFree_or_of_mem_boundary (ω := ω) (d := d)
    ⟨insert_nonempty _ _, _, ht, subset_rfl, ht2, hu⟩
  · exact (h.existsUnique_free_out hd).1
  · exact ⟨_, hd, rfl⟩

include h in
/-- Free darts at two vertices that the edges of the boundary join follow each other along it. -/
theorem eqvGen_of_reflTransGen {x y : Fin n}
    (hxy : Relation.ReflTransGen (fun y z => {y, z} ∈ boundary K 2) x y)
    (d e : {d : K.Dart // IsFree (positive ω) d}) (hd : d.1.1.1 = x) (he : e.1.1.1 = y) :
    Relation.EqvGen (fun a b : {d : K.Dart // IsFree (positive ω) d} => a.1.1.2 = b.1.1.1) d e := by
  induction hxy generalizing e with
  | refl =>
    obtain rfl := Subtype.ext (h.freeUnique _ _ d.2 e.2 (hd.trans he.symm))
    exact .refl _
  | @tail y z _ hyz ih =>
    obtain ⟨f, hf, rfl⟩ := exists_isFree h (singleton_mem_boundary_of_pair hyz)
    refine (ih ⟨f, hf⟩ rfl).trans _ _ _ ?_
    by_cases hfz : f.1.1 = z
    · obtain rfl : ⟨f, hf⟩ = e := Subtype.ext (h.freeUnique f _ hf e.2 (hfz.trans he.symm))
      exact .refl _
    obtain ⟨t, ht, hyzt, -⟩ := hyz.2
    let g : K.Dart := ⟨(f.1.1, z), hfz, (K.isRelLowerSet_faces ht).2 hyzt hyz.1⟩
    obtain hg | hg := isFree_or_of_mem_boundary (ω := ω) (d := g) hyz
    · have hfg := h.freeUnique f g hf hg rfl
      exact .rel _ _ ((congrArg (fun d : K.Dart => d.1.2) hfg).trans he.symm)
    · have hge := h.freeUnique g.swap e.1 hg e.2 he.symm
      exact .symm _ _ (.rel _ _ (congrArg (fun d : K.Dart => d.1.2) hge.symm))

/-- **When a triangulated surface with marked vertices has a closure by discs.**  The complex `K`,
whose vertices are all the numbers below `n`, with the set `P` of triples and the marked vertices
`v`, has a closure by discs if and only if

* its standard realisation is a combinatorial surface with boundary,
* the surface has an orientation for which an increasing list of the vertices of a triangle is
  positive exactly when it lies in `P`, and
* the marked vertices lie on the boundary, and the edges of the boundary lead to every vertex of the
  boundary from exactly one of them: every boundary circle has one marked vertex. -/
theorem nonempty_iff : Nonempty (DiscClosure K P v) ↔
    (∀ x, {x} ∈ K.faces) ∧ (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifoldWithBoundary 2 ∧
      (∃ ω : (onFinsupp (𝕜 := ℝ) K).Orientation 2, ∀ t : Fin 3 → Fin n, StrictMono t →
        univ.image t ∈ K.faces → (t ∈ P ↔ ω.toFun (basisList t) = 1)) ∧
      (∀ j, {v j} ∈ boundary K 2) ∧ ∀ x, {x} ∈ boundary K 2 →
        ∃! j, Relation.ReflTransGen (fun y z => {y, z} ∈ boundary K 2) (v j) x := by
  constructor
  · rintro ⟨S⟩
    refine ⟨fun x => ?_, S.isCombinatorialManifoldWithBoundary, S.exists_orientation,
      S.singleton_mem_boundary, fun x => S.existsUnique_reflTransGen⟩
    obtain ⟨d, rfl⟩ := S.vert_surjective x
    exact (K.isRelLowerSet_faces d.2.2).2 (singleton_subset_iff.2 (mem_insert_self _ _))
      (singleton_nonempty _)
  · rintro ⟨h0, hK, ⟨ω, hω⟩, hv, hc⟩
    have h := isCoherent_positive hK ω h0
    have hb (d : {d : K.Dart // IsFree (positive ω) d}) : {d.1.1.1} ∈ boundary K 2 :=
      singleton_mem_boundary_of_pair (mem_boundary_of_isFree hK d.2)
    choose L hL hL' using fun d => hc _ (hb d)
    have hadj (d e : {d : K.Dart // IsFree (positive ω) d}) (hde : d.1.1.2 = e.1.1.1) :
        L d = L e := by
      refine hL' e _ ((hL d).tail ?_)
      rw [← hde]
      exact mem_boundary_of_isFree hK d.2
    have hconn (d e : {d : K.Dart // IsFree (positive ω) d}) (hde : L d = L e) :
        Relation.EqvGen (fun a b : {d : K.Dart // IsFree (positive ω) d} => a.1.1.2 = b.1.1.1)
          d e := by
      obtain ⟨f, hf, hfv⟩ := exists_isFree h (hv (L d))
      exact .trans _ _ _ (.symm _ _ (eqvGen_of_reflTransGen h (hL d) ⟨f, hf⟩ d hfv rfl))
        (eqvGen_of_reflTransGen h (hL e) ⟨f, hf⟩ e (hde ▸ hfv) rfl)
    have hbase (j : ι) : ∃ d : {d : K.Dart // IsFree (positive ω) d}, L d = j ∧ d.1.1.1 = v j := by
      obtain ⟨f, hf, hfv⟩ := exists_isFree h (hv j)
      exact ⟨⟨f, hf⟩, (hL' ⟨f, hf⟩ j (by rw [hfv])).symm, hfv⟩
    obtain ⟨S⟩ := h.nonempty_discClosure L hadj hconn hbase
    refine ⟨S.congr fun t => (hω _ (Fin.strictMono_iff_lt_succ.2 fun i => ?_) ?_).symm⟩
    · fin_cases i
      exacts [t.2.1, t.2.2.1]
    · rw [image_univ_fin_three]
      exact t.2.2.2

end TuraevViro.DiscClosure

end
