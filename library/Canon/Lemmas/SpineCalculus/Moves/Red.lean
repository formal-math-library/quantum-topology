/-
Absorbing a marked vertex into the link.
-/
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves
import Canon.Lemmas.SpineCalculus.Moves.MarkedMoves
import Canon.Lemmas.SpineCalculus.Moves.Reroute
import Canon.Lemmas.SpineCalculus.Moves.Star

/-!
# Absorbing a marked vertex

A marked vertex is absorbed where a face has it as a vertex and the opposite edge in the link, by
rerouting the link through it. When there is no such face the star of the mark has a frontier.
Absorption is carried along by carrying homeomorphisms.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Carrying.touch`: a touch carried along.
* `SpineCalculus.LinkedTriangulation.Marked.Red P x`: `x` is a rerouting at the mark of `P`.

## Main statements

* `SpineCalculus.LinkedTriangulation.Marked.exists_isFrontier`: without absorption a frontier.
* `SpineCalculus.LinkedTriangulation.Marked.Red.of_carrying`: absorption is carried along.
-/

open TuraevViro

noncomputable section

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M} {X Y : LinkedTriangulation M}

namespace Carrying

/-- A carrying homeomorphism carries equal edges to equal edges. -/
theorem edgeOf_congr (C : Carrying f X Y) {t u : X.tri.Tet} {a b c d : Fin 4} (hab : a ≠ b)
    (hcd : c ≠ d) (h : edgeOf X.tri t a b = edgeOf X.tri u c d) :
    edgeOf Y.tri (C.tet t) (C.vertex t a) (C.vertex t b) =
      edgeOf Y.tri (C.tet u) (C.vertex u c) (C.vertex u d) := by
  have hXI := X.quasiRegular.1
  have hYI := Y.quasiRegular.1
  rw [edgeOf_eq hab, edgeOf_eq hcd] at h
  rw [edgeOf_eq ((C.vertex t).injective.ne hab), edgeOf_eq ((C.vertex u).injective.ne hcd)]
  have hmap : ∀ (w : X.tri.Tet) (p q : Fin 4) (r : unitInterval),
      f (QuantumHyperbolic.edgePath X.tri hXI w p q r) =
        QuantumHyperbolic.edgePath Y.tri hYI (C.tet w) (C.vertex w p) (C.vertex w q) r := by
    intro w p q r
    rw [edgePath_eq hXI, edgePath_eq hYI]
    refine (C.map_eq w ⟨_, (segmentPoint hXI w p q r).2.1⟩).trans
      (congrArg (Y.tri.tetrahedronMap (C.tet w)) (Subtype.ext (funext fun i => ?_)))
    simp [segmentPoint, renamePoint, simplexPoint, Pi.single_apply, Equiv.symm_apply_eq]
    rfl
  have hγ : (fun r => QuantumHyperbolic.edgePath X.tri hXI t a b r) ∈
      edgeCurves hXI u ⟨{c, d}, Finset.card_pair hcd⟩ :=
    edgeCurves_eq_of_edge_eq hXI h ▸ ⟨a, b, rfl, rfl⟩
  obtain ⟨c', d', hs, hγ⟩ := hγ
  refine edge_eq_of_mem_edgeCurves hYI
    (γ := fun r => f (QuantumHyperbolic.edgePath X.tri hXI t a b r))
    ⟨_, _, rfl, funext fun r => hmap t a b r⟩ ⟨C.vertex u c', C.vertex u d', ?_, ?_⟩
  · simpa [Finset.image_insert] using congrArg (Finset.image (C.vertex u)) hs
  · exact funext fun r => (congrArg f (congrFun hγ r)).trans (hmap u c' d' r)

/-- Edges are equal exactly when the carried edges are. -/
theorem edgeOf_congr_iff (C : Carrying f X Y) {t u : X.tri.Tet} {a b c d : Fin 4} (hab : a ≠ b)
    (hcd : c ≠ d) :
    edgeOf Y.tri (C.tet t) (C.vertex t a) (C.vertex t b) =
        edgeOf Y.tri (C.tet u) (C.vertex u c) (C.vertex u d) ↔
      edgeOf X.tri t a b = edgeOf X.tri u c d := by
  refine ⟨fun h => ?_, C.edgeOf_congr hab hcd⟩
  have h' := C.symm.edgeOf_congr ((C.vertex t).injective.ne hab) ((C.vertex u).injective.ne hcd) h
  have key : ∀ (w : X.tri.Tet) (p q : Fin 4),
      edgeOf X.tri (C.symm.tet (C.tet w)) (C.symm.vertex (C.tet w) (C.vertex w p))
        (C.symm.vertex (C.tet w) (C.vertex w q)) = edgeOf X.tri w p q := by
    intro w p q
    have aux : ∀ w' : X.tri.Tet, w' = w → edgeOf X.tri w' ((C.vertex w')⁻¹ (C.vertex w p))
        ((C.vertex w')⁻¹ (C.vertex w q)) = edgeOf X.tri w p q := by
      rintro w' rfl
      simp
    exact aux _ (C.tet.symm_apply_apply w)
  rw [key, key] at h'
  exact h'

/-- A touch carried along. -/
def touch (C : Carrying f X Y) (c : X.Touch) : Y.Touch where
  tet := C.tet c.tet
  fst := C.vertex c.tet c.fst
  mid := C.vertex c.tet c.mid
  snd := C.vertex c.tet c.snd
  fst_ne_mid := (C.vertex c.tet).injective.ne c.fst_ne_mid
  snd_ne_mid := (C.vertex c.tet).injective.ne c.snd_ne_mid
  fst_ne_snd := (C.vertex c.tet).injective.ne c.fst_ne_snd
  free := C.apply_cornerPoint c.tet c.mid ▸ C.isFree_apply c.free
  mem := (C.link_iff _ _ _ c.fst_ne_snd).2 c.mem

/-- The free vertex of a carried touch. -/
theorem point_touch (C : Carrying f X Y) (c : X.Touch) : (C.touch c).point = f c.point :=
  (C.apply_cornerPoint c.tet c.mid).symm

/-- The same homeomorphism carries the rerouted triangulation to the carried rerouting. -/
def reroute (C : Carrying f X Y) (c : X.Touch) : Carrying f c.reroute (C.touch c).reroute where
  tet := C.tet
  vertex := C.vertex
  map_eq := C.map_eq
  link_iff (t : X.tri.Tet) a b h := by
    show edgeOf Y.tri _ _ _ ∈ (C.touch c).newEdges ↔ edgeOf X.tri t a b ∈ c.newEdges
    simp only [Touch.newEdges, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact or_congr (C.edgeOf_congr_iff h c.fst_ne_mid)
      (or_congr (C.edgeOf_congr_iff h c.snd_ne_mid.symm)
        (and_congr (C.link_iff t a b h) (not_congr (C.edgeOf_congr_iff h c.fst_ne_snd))))

end Carrying

namespace Marked

variable {P : Marked M}

/-- The state `x` is got from `P` by rerouting the link through the mark. -/
def Red (P : Marked M) (x : LinkedTriangulation M) : Prop :=
  ∃ c : P.base.Touch, c.point = P.mark ∧ c.reroute = x

/-- Absorbing lowers the level by one. -/
theorem Red.level_eq {x : LinkedTriangulation M} (h : P.Red x) : P.base.level = x.level + 1 := by
  obtain ⟨c, -, rfl⟩ := h
  exact c.level_reroute

/-- The mark is not an end of a link edge. -/
theorem notMem_edgeEnds (P : Marked M) {e : P.base.tri.Edge} (he : e ∈ P.base.linkEdges) :
    P.mark ∉ edgeEnds P.base.quasiRegular e :=
  P.isFree.2 e he

/-- The star of the mark is not empty. -/
theorem vertexStar_nonempty (P : Marked M) :
    (vertexStar P.base.quasiRegular P.mark).Nonempty :=
  let ⟨t, a, h⟩ := P.isFree.1
  ⟨t, mem_vertexStar.2 ⟨a, h⟩⟩

/-- The mark can be absorbed exactly when it is touched at an edge of the link. -/
theorem exists_red_iff :
    (∃ x, P.Red x) ↔ ∃ e ∈ P.base.linkEdges, IsTouchedAt P.base.quasiRegular P.mark e := by
  constructor
  · rintro ⟨_, c, hc, -⟩
    exact ⟨_, c.mem, c.tet, c.fst, c.snd, c.mid, c.fst_ne_snd, c.fst_ne_mid.symm,
      c.snd_ne_mid.symm, rfl, hc⟩
  · rintro ⟨e, he, t, a, b, m, hab, hma, hmb, rfl, hm⟩
    exact ⟨_, ⟨t, a, m, b, hma.symm, hmb.symm, hab, hm.symm ▸ P.isFree, he⟩, hm, rfl⟩

/-- A mark that cannot be absorbed has a frontier side. -/
theorem exists_isFrontier [PreconnectedSpace M] (h : ∀ x, ¬ P.Red x) :
    ∃ s, IsFrontier P.base.quasiRegular P.mark s := by
  obtain ⟨e, he⟩ := P.base.nonempty
  have hnt : ¬ IsTouchedAt P.base.quasiRegular P.mark e := fun ht =>
    let ⟨x, hx⟩ := exists_red_iff.2 ⟨e, he, ht⟩
    h x hx
  obtain ⟨t, -, -, ht, -⟩ := exists_two_notMem_vertexStar (P.notMem_edgeEnds he) hnt
  obtain ⟨s, hs, -⟩ := exists_isFrontier_target_ne P.vertexStar_nonempty (P.notMem_edgeEnds he)
    hnt ht
  exact ⟨s, hs⟩

/-- Absorption is carried along by a carrying homeomorphism that carries the mark. -/
theorem Red.of_carrying {Q : Marked M} (C : Carrying f P.base Q.base) (hm : f P.mark = Q.mark)
    {x : LinkedTriangulation M} (h : P.Red x) :
    ∃ y, Q.Red y ∧ Nonempty (Carrying f x y) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨_, ⟨C.touch c, (C.point_touch c).trans (by rw [hc, hm]), rfl⟩, ⟨C.reroute c⟩⟩

/-- Absorption commutes with an isotopy that carries the mark. -/
theorem Red.exists_isIsotopicTo {Q : Marked M} {g : unitInterval → M ≃ₜ M}
    (hc : Continuous fun p : unitInterval × M => g p.1 p.2) (h0 : g 0 = Homeomorph.refl M)
    (C : Carrying (g 1) P.base Q.base) (hm : g 1 P.mark = Q.mark) {x : LinkedTriangulation M}
    (h : P.Red x) : ∃ y, Q.Red y ∧ x.IsIsotopicTo y := by
  obtain ⟨y, hy, hC⟩ := h.of_carrying C hm
  exact ⟨y, hy, g, hc, h0, hC⟩

end Marked

end SpineCalculus.LinkedTriangulation
