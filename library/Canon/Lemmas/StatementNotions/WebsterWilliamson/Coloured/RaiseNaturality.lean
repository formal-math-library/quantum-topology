import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlaggedMove
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RaiseMap

/-!
# Naturality of the map of a positive letter

Let two webs differ in the strand of one index. A change of the other edges gives webs that differ
in the same way. The maps of a positive letter commute with the inverse images, and with the
products with classes that come from both webs.

## Main results

* `WebsterWilliamson.Web.Move.Hom.raise_pull`: the map of a positive letter is natural.
* `WebsterWilliamson.Web.Move.raise_mul`: products with classes that come from both webs.
* `WebsterWilliamson.Web.Move.raise_edgeMap`: the map of a positive letter acts on every copy.
-/

open CategoryTheory Soergel

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

attribute [ext] Web.Hom Web.Pivot

variable {N : ℕ} {k R : Type} [Field k] [CommRing R] {T : FlagTheory.{w} k R} (I : T.PivotImage)

theorem QuotientStack.FlagTheory.PivotImage.push_pull_of_eq {V U : Web N} {p q : V.Pivot}
    (h : p = q) (hp : Function.Injective (V.edge (V.left p.vertex)))
    (hq : Function.Injective (V.edge (V.left q.vertex))) {g : p.web.Hom U} {g' : q.web.Hom U}
    (hv : g.vertex = g'.vertex) (he : g.edge = g'.edge) (hg : (g.map k).IsSmooth)
    (hg' : (g'.map k).IsSmooth) (y : T.H (U.stack k)) :
    I.push p hp (T.pull hg y) = I.push q hq (T.pull hg' y) := by
  subst h
  obtain rfl : g = g' := Web.Hom.ext hv he
  rfl

namespace Web

variable {V V' W W' : Web N}

theorem Hom.strandCharacter_onGroup (f : V.Hom W) {x : W.Edge} {x' : V.Edge} (hx : f.edge x = x')
    {p p' : Fin N} (hp : p = p') (h : ∀ q, W.edge x q = W.edge x p → q = p)
    (h' : ∀ q, V.edge x' q = V.edge x' p' → q = p') (A : Type) [CommRing A] [Algebra k A]
    (g : (V.stack k).Group A) : (W.strandCharacter k x p h).value A ((f.map k).onGroup A g) =
      (V.strandCharacter k x' p' h').value A g := by
  subst hx hp
  rfl

namespace Move

namespace Hom

variable {m : V.Move V'} {m' : W.Move W'} (f : m.Hom m')

theorem source_leftEdge : f.source.edge m'.leftEdge = m.leftEdge :=
  (f.source.left_vertex _).symm.trans (congrArg V.left f.vertex_center)

theorem source_rightEdge : f.source.edge m'.rightEdge = m.rightEdge :=
  (f.source.right_vertex _).symm.trans (congrArg V.right f.vertex_center)

/-- The map between the webs in which the index is split off the edge on the left. -/
def leftWeb : m.leftWeb.Hom m'.leftWeb where
  vertex := f.source.vertex
  edge := f.source.edge
  left_vertex := f.source.left_vertex
  right_vertex := f.source.right_vertex
  vertex_eq := f.source.vertex_eq
  edge_eq x i j h := by
    obtain rfl | hx := eq_or_ne x m'.leftEdge
    · have h' : m.leftWeb.edge m.leftEdge i = m.leftWeb.edge m.leftEdge j := f.source_leftEdge ▸ h
      refine (W.splitEdge_self_eq_iff _ _).2 (((V.splitEdge_self_eq_iff _ _).1 h').imp_right ?_)
      exact fun h ↦ ⟨f.index_eq ▸ h.1, f.index_eq ▸ h.2.1,
        f.source.edge_eq _ i j (f.source_leftEdge.symm ▸ h.2.2)⟩
    · refine .trans (congrFun (W.splitEdge_of_ne _ _ hx) i) (.trans ?_
        (congrFun (W.splitEdge_of_ne _ _ hx) j).symm)
      exact f.source.edge_eq x i j (V.edge_eq_of_splitEdge _ _ h)

/-- The map between the webs with flags on the left. -/
def flagWeb : m.flagWeb.Hom m'.flagWeb where
  vertex := f.source.vertex
  edge := f.source.edge
  left_vertex := f.source.left_vertex
  right_vertex := f.source.right_vertex
  vertex_eq := f.source.vertex_eq
  edge_eq x i j h := by
    obtain rfl | hx := eq_or_ne x m'.leftEdge
    · have h' : m.flagWeb.edge m.leftEdge = id :=
        flagsAt_edge_of_mem (W := m.web) (Set.mem_singleton m.leftEdge)
      rw [f.source_leftEdge] at h
      exact congrArg _ ((congrFun h' i).symm.trans (h.trans (congrFun h' j)))
    · have h' : m'.flagWeb.edge x = m'.web.edge x :=
        flagsAt_edge_of_notMem (W := m'.web) (s := {m'.leftEdge}) hx
      rw [h']
      exact f.web.edge_eq x i j ((m.web.fromFlagsAt _).edge_eq _ i j h)

variable (hl : ∀ i j, W.edge m'.leftEdge i = W.edge m'.leftEdge j →
    V.edge m.leftEdge i = V.edge m.leftEdge j)
  (hr : ∀ i j, W.edge m'.rightEdge i = W.edge m'.rightEdge j →
    V.edge m.rightEdge i = V.edge m.rightEdge j)

include f hl in
theorem strandSize_leftEdge :
    W.strandSize m'.leftEdge m'.index = V.strandSize m.leftEdge m.index := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [f.index_eq]
  exact ⟨hl _ _, fun h ↦ f.source.edge_eq _ _ _ (f.source_leftEdge ▸ h)⟩

include f hr in
theorem strandSize_rightEdge :
    m'.leftWeb.strandSize m'.rightEdge m'.index = m.leftWeb.strandSize m.rightEdge m.index := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  have h : m.leftWeb.edge m.rightEdge = V.edge m.rightEdge :=
    V.splitEdge_of_ne _ _ m.left_ne_right'.symm
  have h' : m'.leftWeb.edge m'.rightEdge = W.edge m'.rightEdge :=
    W.splitEdge_of_ne _ _ m'.left_ne_right'.symm
  rw [f.index_eq, h, h']
  exact ⟨hr _ _, fun h ↦ f.source.edge_eq _ _ _ (f.source_rightEdge ▸ h)⟩

include f hl in
theorem blockExponents_leftEdge :
    blockExponents (m'.web.edge m'.leftEdge) = blockExponents (m.web.edge m.leftEdge) := by
  refine blockExponents_congr fun i j ↦ ?_
  rw [m'.web_edge_eq_iff (.inl rfl), m.web_edge_eq_iff (.inl rfl), f.index_eq]
  exact or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨hl _ _, fun h ↦ f.source.edge_eq _ _ _ (f.source_leftEdge ▸ h)⟩)

variable [Finite V.Vertex] [Finite V.Edge] [Finite W.Vertex] [Finite W.Edge]

include hl hr in
/-- The map of a positive letter is natural. -/
theorem raise_pull (y : T.H (W'.stack k)) : m.raise I (T.pull (f.isSmooth_target k) y) =
    T.pull (f.isSmooth_source k) (m'.raise I y) := by
  have hw : (f.web.map k).IsSmooth := f.web.isSmooth_map k f.injective_vertex f.source_vertex_eq
  have hw' : (f.leftWeb.map k).IsSmooth :=
    f.leftWeb.isSmooth_map k f.injective_vertex f.source_vertex_eq
  have hf : (f.flagWeb.map k).IsSmooth :=
    f.flagWeb.isSmooth_map k f.injective_vertex f.source_vertex_eq
  have h₀ : m'.flagPivot.pullback f.flagWeb = m.flagPivot := Pivot.ext f.vertex_center f.index_eq
  have h₁ (y) : I.push m.flagPivot m.injective_edge_flagPivot
      (T.pull m.isSmooth_flagTarget (T.pull (f.isSmooth_target k) y)) =
        T.pull hf (I.push m'.flagPivot m'.injective_edge_flagPivot
          (T.pull m'.isSmooth_flagTarget y)) := by
    let g := f.target.comp m.flagTarget
    let g' := m'.flagTarget.comp (m'.flagPivot.webMap (f := f.flagWeb) f.injective_vertex)
    have hm : ((m'.flagPivot.webMap (f := f.flagWeb) f.injective_vertex).map k).IsSmooth :=
      m'.flagPivot.isSmooth_webMap (f := f.flagWeb) f.injective_vertex k f.source_vertex_eq
    have hg : (g.map k).IsSmooth :=
      Hom.map_comp (k := k) f.target m.flagTarget ▸ (f.isSmooth_target k).comp m.isSmooth_flagTarget
    have hg' : (g'.map k).IsSmooth :=
      Hom.map_comp (k := k) m'.flagTarget _ ▸ m'.isSmooth_flagTarget.comp hm
    refine .trans ?_ (I.pull_push (f := f.flagWeb) f.injective_vertex f.source_vertex_eq
      m'.flagPivot m'.injective_edge_flagPivot _).symm
    rw [T.pull_pull_of_eq (f.isSmooth_target k) m.isSmooth_flagTarget hg (Hom.map_comp ..)]
    refine .trans ?_ (congrArg _ (T.pull_pull_of_eq m'.isSmooth_flagTarget hm hg'
      (Hom.map_comp ..) _).symm)
    exact I.push_pull_of_eq h₀.symm _ _ (funext fun a ↦ (f.vertex_apply a).symm)
      (funext fun x ↦ (f.edge_apply x).symm) hg hg' y
  have h₂ (y) : T.constantTerm m.web m.leftEdge (T.pull hf y) =
      T.pull hw (T.constantTerm m'.web m'.leftEdge y) := by
    refine T.constantTerm_map (f.blockExponents_leftEdge hl) (fun y ↦ ?_) (fun i y ↦ ?_) y
    · refine (T.pull_pull ..).trans ?_
      exact (T.pull_pull_of_eq hw (m.web.isSmooth_fromFlagsAt _ k) _ rfl y).symm
    · exact T.pull_mul hf (f.flagWeb.strandCharacter_onGroup f.source_leftEdge rfl _ _) y
  have h₃ (y) : T.splitImage m.leftWeb m.rightEdge m.index (T.pull hw y) =
      T.pull hw' (T.splitImage m'.leftWeb m'.rightEdge m'.index y) := by
    refine T.splitImage_map (f.strandSize_rightEdge hr) (fun y ↦ ?_) (fun y ↦ ?_) y
    · refine (T.pull_pull ..).trans ?_
      exact (T.pull_pull_of_eq hw' (m.leftWeb.isSplit_fromSplitOff _ _).isSmooth _ rfl y).symm
    · exact T.pull_mul hw (f.web.strandCharacter_onGroup f.source_rightEdge f.index_eq _ _) y
  have h₄ (y) : T.splitImage V m.leftEdge m.index (T.pull hw' y) =
      T.pull (f.isSmooth_source k) (T.splitImage W m'.leftEdge m'.index y) := by
    refine T.splitImage_map (f.strandSize_leftEdge hl) (fun y ↦ ?_) (fun y ↦ ?_) y
    · refine (T.pull_pull ..).trans ?_
      exact (T.pull_pull_of_eq (f.isSmooth_source k) (V.isSplit_fromSplitOff _ _).isSmooth _ rfl
        y).symm
    · exact T.pull_mul hw' (f.leftWeb.strandCharacter_onGroup f.source_leftEdge f.index_eq _ _) y
  simp only [raise, LinearMap.comp_apply, h₁, h₂, h₃, h₄]

end Hom

variable (m : W.Move W') [Finite W.Vertex] [Finite W.Edge]

/-- The map of a positive letter commutes with the product with a class that comes from both
webs. -/
theorem raise_mul {χ : Character (W.stack k)} {χ' : Character (W'.stack k)}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (m.pivot.cell k).Group A),
      χ.value A ((m.toSource k).onGroup A g) = χ'.value A ((m.toTarget k).onGroup A g))
    (y : T.H (W'.stack k)) : m.raise I (T.mul χ' y) = T.mul χ (m.raise I y) := by
  have key {S S' : QuotientStack k} (φ : Map S S') (ψ : Character S') : ∃ ψ' : Character S,
      ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
        ψ.value A (φ.onGroup A g) = ψ'.value A g := ⟨ψ.pullback φ, fun _ _ _ _ ↦ rfl⟩
  obtain ⟨χ₁, h₁⟩ := key ((W.fromSplitOff m.leftEdge m.index).map k) χ
  obtain ⟨χ₂, h₂⟩ := key ((m.leftWeb.fromSplitOff m.rightEdge m.index).map k) χ₁
  obtain ⟨χ₃, h₃⟩ := key ((m.web.fromFlagsAt {m.leftEdge}).map k) χ₂
  obtain ⟨χ₄, h₄⟩ := key (m.flagTarget.map k) χ'
  simp only [raise, LinearMap.comp_apply]
  rw [T.pull_mul _ h₄, I.push_mul _ _ (χ := χ₃) fun A _ _ g ↦ ?_, T.constantTerm_mul h₃,
    T.splitImage_mul h₂, T.splitImage_mul h₁]
  rw [← h₄, ← h₃, ← h₂, ← h₁]
  exact (h A (((m.web.fromFlagsAt {m.leftEdge}).map k).onGroup A g)).symm

variable {x₀ : W.Edge} {x₁ : W'.Edge} (hx : m.edge x₁ = x₀) (hl : W'.left m.center ≠ x₁)
  (hr : W'.right m.center ≠ x₁)

include hl in
/-- The map of a positive letter acts on every copy of the cohomology. -/
theorem raise_edgeMap (E : Finset (Fin N → ℕ)) (y : E → T.H (W'.stack k)) :
    (m.flagged hx hr).raise I (T.edgeMap W' x₁ E y) =
      T.edgeMap W x₀ E fun e ↦ m.raise I (y e) := by
  subst hx
  have h (x : W.Edge) (x' : W'.Edge) (h : x = m.edge x') (hx : x' ≠ x₁) :
      (W.flagsAt {m.edge x₁}).edge x = W.edge x :=
    flagsAt_edge_of_notMem (s := {m.edge x₁}) (h ▸ m.edge.injective.ne hx)
  have h₁ := h m.leftEdge _ (m.left_vertex _) hl
  have h₂ := h m.rightEdge _ (m.right_vertex _) hr
  refine T.map_edgeMap (fun y ↦ ?_)
    (fun i ↦ (m.flagged rfl hr).raise_mul I fun _ _ _ _ ↦ rfl) E y
  exact (m.fromFlagsAt (m.apply_mem_singleton_iff rfl) hl hr).raise_pull I
    (fun i j h ↦ (congrFun h₁ i).trans (h.trans (congrFun h₁ j).symm))
    (fun i j h ↦ (congrFun h₂ i).trans (h.trans (congrFun h₂ j).symm)) y

end Move

end Web

end WebsterWilliamson
