import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealVertex
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic

/-!
# Restriction of an ideal triangulation to an open and closed part of the surface

A surface with an ideal triangulation need not be connected.  An open and closed part `U` of it
is a union of faces, and the faces that lie in `U` triangulate `U`.  This file describes such a
triangulation of `U` by a relation, so that the index sets of its faces and edges can be chosen
freely: an ideal triangulation `T₀` of `U` is a *restriction* of the ideal triangulation `T` of
the surface along injections `a` of faces and `b` of edges when the side labels and the
characteristic maps of the faces correspond.

## Main definitions

* `Surface.IdealTriangulation.IsRestriction T U T₀ a b`: the relation.
* `Surface.IdealTriangulation.reindexBoth`: an ideal triangulation with its faces and its edges
  indexed by other sets.
* `Surface.IdealTriangulation.restrictClopen`: the restriction to an open and closed set, with
  faces and edges indexed by subtypes.

## Main statements

* `Surface.IdealTriangulation.faceSet_subset_or_subset_compl`: a face lies in an open and closed
  set or in its complement.
* `Surface.IdealTriangulation.isClopen_connectedComponent`: the connected components of a
  surface with an ideal triangulation are open and closed.
* `Surface.IdealTriangulation.IsRestriction.range_face`,
  `Surface.IdealTriangulation.IsRestriction.range_edge`: the faces and the edges of a
  restriction are those that lie in `U`.
* `Surface.IdealTriangulation.IsRestriction.image_edgeSet`, `image_faceSet`: the edges and the
  faces of a restriction are those of the triangulation.
* `Surface.IdealTriangulation.exists_isRestriction_of_range`: a restriction exists along any
  injections onto the faces and the edges that lie in `U`.
* `Surface.IdealTriangulation.IsRestriction.exists_isRestriction`: a restriction of another
  ideal triangulation of the surface exists with the same index sets.
-/

open Set Topology

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-! ### Faces and open and closed sets -/

/-- A face of an ideal triangulation is a preconnected subset of the surface. -/
theorem isPreconnected_faceSet (T : IdealTriangulation S F E) (f : F) :
    IsPreconnected (T.faceSet f) :=
  isPreconnected_range (T.continuous_faceMap f)

/-- A face contains the edges on which its sides lie. -/
theorem edgeSet_side_subset_faceSet (T : IdealTriangulation S F E) (f : F) (k : Fin 3) :
    T.edgeSet (T.side f k) ⊆ T.faceSet f := by
  rw [T.edgeSet_side]
  exact image_subset_range _ _

/-- A face that meets an open and closed set lies in it. -/
theorem faceSet_subset_of_mem (T : IdealTriangulation S F E) {U : Set S} (hU : IsClopen U)
    {f : F} {s : S} (hs : s ∈ T.faceSet f) (hsU : s ∈ U) : T.faceSet f ⊆ U :=
  (T.isPreconnected_faceSet f).subset_isClopen hU ⟨s, hs, hsU⟩

/-- A face lies in an open and closed set or in its complement. -/
theorem faceSet_subset_or_subset_compl (T : IdealTriangulation S F E) {U : Set S}
    (hU : IsClopen U) (f : F) : T.faceSet f ⊆ U ∨ T.faceSet f ⊆ Uᶜ := by
  obtain ⟨s, hs⟩ := T.faceSet_nonempty f
  by_cases hsU : s ∈ U
  · exact Or.inl (T.faceSet_subset_of_mem hU hs hsU)
  · exact Or.inr (T.faceSet_subset_of_mem hU.compl hs hsU)

/-- An edge that meets an open and closed set lies in it. -/
theorem edgeSet_subset_of_mem (T : IdealTriangulation S F E) {U : Set S} (hU : IsClopen U)
    {e : E} {s : S} (hs : s ∈ T.edgeSet e) (hsU : s ∈ U) : T.edgeSet e ⊆ U :=
  (T.isConnected_edgeSet e).isPreconnected.subset_isClopen hU ⟨s, hs, hsU⟩

/-- An edge lies in an open and closed set or in its complement. -/
theorem edgeSet_subset_or_subset_compl (T : IdealTriangulation S F E) {U : Set S}
    (hU : IsClopen U) (e : E) : T.edgeSet e ⊆ U ∨ T.edgeSet e ⊆ Uᶜ := by
  obtain ⟨s, hs⟩ := T.edgeSet_nonempty e
  by_cases hsU : s ∈ U
  · exact Or.inl (T.edgeSet_subset_of_mem hU hs hsU)
  · exact Or.inr (T.edgeSet_subset_of_mem hU.compl hs hsU)

/-- A side of a face that lies in an open and closed set lies on an edge in that set, and
conversely. -/
theorem edgeSet_side_subset_iff (T : IdealTriangulation S F E) {U : Set S} (hU : IsClopen U)
    (f : F) (k : Fin 3) : T.edgeSet (T.side f k) ⊆ U ↔ T.faceSet f ⊆ U := by
  obtain ⟨s, hs⟩ := T.edgeSet_nonempty (T.side f k)
  have hsf := T.edgeSet_side_subset_faceSet f k hs
  exact ⟨fun h => T.faceSet_subset_of_mem hU hsf (h hs),
    fun h => T.edgeSet_subset_of_mem hU hs (h hsf)⟩

/-! ### Re-indexing the faces and the edges -/

/-- An ideal triangulation with its faces indexed through a bijection `φ` and its edges through
a bijection `ψ`: the face `f` is the face `φ f` of the given triangulation, and its side `k`
lies on the edge with the index `ψ.symm` of the index of the side `k` of `φ f`. -/
def reindexBoth {F₁ E₁ : Type*} (T : IdealTriangulation S F E) (φ : F₁ ≃ F) (ψ : E₁ ≃ E) :
    IdealTriangulation S F₁ E₁ where
  side f k := ψ.symm (T.side (φ f) k)
  finite_faces := haveI := T.finite_faces; Finite.of_equiv F φ.symm
  side_surjective e := by
    obtain ⟨f, k, h⟩ := T.side_surjective (ψ e)
    exact ⟨φ.symm f, k, by rw [Equiv.apply_symm_apply, h, Equiv.symm_apply_apply]⟩
  side_le_two p q r hpq hqr := by
    have h := T.side_le_two (φ p.1, p.2) (φ q.1, q.2) (φ r.1, r.2) (ψ.symm.injective hpq)
      (ψ.symm.injective hqr)
    have key : ∀ x y : F₁ × Fin 3, (φ x.1, x.2) = (φ y.1, y.2) → x = y := fun x y hxy =>
      Prod.ext (φ.injective (Prod.mk.inj hxy).1) (Prod.mk.inj hxy).2
    rcases h with h | h | h
    · exact Or.inl (key _ _ h)
    · exact Or.inr (Or.inl (key _ _ h))
    · exact Or.inr (Or.inr (key _ _ h))
  toHomeomorph :=
    (IdealRealization.mapHomeomorph φ ψ fun f k => (Equiv.apply_symm_apply ψ _).symm).trans
      T.toHomeomorph

/-- The sides of a re-indexed ideal triangulation. -/
theorem reindexBoth_side {F₁ E₁ : Type*} (T : IdealTriangulation S F E) (φ : F₁ ≃ F)
    (ψ : E₁ ≃ E) (f : F₁) (k : Fin 3) :
    (T.reindexBoth φ ψ).side f k = ψ.symm (T.side (φ f) k) :=
  rfl

/-- The characteristic maps of the faces of a re-indexed ideal triangulation. -/
theorem reindexBoth_faceMap {F₁ E₁ : Type*} (T : IdealTriangulation S F E) (φ : F₁ ≃ F)
    (ψ : E₁ ≃ E) (f : F₁) (x : idealTriangle) :
    (T.reindexBoth φ ψ).faceMap f x = T.faceMap (φ f) x :=
  rfl

/-! ### Restrictions -/

/-- The connected components of a space with an ideal triangulation are open and closed: each
of them is a union of faces. -/
theorem isClopen_connectedComponent (T : IdealTriangulation S F E) (x : S) :
    IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent, T.isOpen_iff_faceMap.2 fun f => ?_⟩
  by_cases hf : (T.faceSet f ∩ connectedComponent x).Nonempty
  · obtain ⟨y, hyf, hyx⟩ := hf
    have hsub : T.faceSet f ⊆ connectedComponent x := by
      rw [connectedComponent_eq hyx]
      exact (T.isPreconnected_faceSet f).subset_connectedComponent hyf
    convert isOpen_univ
    exact eq_univ_of_forall fun p => hsub ⟨p, rfl⟩
  · convert isOpen_empty
    exact eq_empty_of_forall_notMem fun p hp => hf ⟨_, ⟨p, rfl⟩, hp⟩

/-- The ideal triangulation `T₀` of the part `U` of a surface is a *restriction* of the ideal
triangulation `T` of the surface, along the maps `a` of faces and `b` of edges: these maps are
injective, the side `k` of the face `a f` of `T` lies on the edge `b e` when the side `k` of the
face `f` of `T₀` lies on `e`, and the characteristic map of the face `f` of `T₀` is that of the
face `a f` of `T`. -/
structure IsRestriction {F₀ E₀ : Type*} (T : IdealTriangulation S F E) (U : Set S)
    (T₀ : IdealTriangulation U F₀ E₀) (a : F₀ → F) (b : E₀ → E) : Prop where
  /-- Different faces of the restriction are different faces of the triangulation. -/
  face_injective : Function.Injective a
  /-- Different edges of the restriction are different edges of the triangulation. -/
  edge_injective : Function.Injective b
  /-- The sides of the faces carry corresponding labels. -/
  side_eq : ∀ f k, T.side (a f) k = b (T₀.side f k)
  /-- The faces have the same characteristic maps. -/
  faceMap_eq : ∀ f x, (T₀.faceMap f x : S) = T.faceMap (a f) x

/-- The edges of a re-indexed ideal triangulation. -/
theorem reindexBoth_edgeSet {F₁ E₁ : Type*} (T : IdealTriangulation S F E) (φ : F₁ ≃ F)
    (ψ : E₁ ≃ E) (e : E₁) : (T.reindexBoth φ ψ).edgeSet e = T.edgeSet (ψ e) := by
  ext s
  constructor
  · rintro ⟨f, k, x, hfk, hx, rfl⟩
    exact ⟨φ f, k, x, by rw [← hfk, reindexBoth_side, Equiv.apply_symm_apply], hx, rfl⟩
  · rintro ⟨f, k, x, hfk, hx, rfl⟩
    exact ⟨φ.symm f, k, x, by
      rw [reindexBoth_side, Equiv.apply_symm_apply, hfk, Equiv.symm_apply_apply], hx, by
      rw [reindexBoth_faceMap, Equiv.apply_symm_apply]⟩

namespace IsRestriction

variable {F₀ E₀ : Type*} {T : IdealTriangulation S F E} {U : Set S}
  {T₀ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E}

/-- A face of a restriction is the corresponding face of the triangulation. -/
theorem image_faceSet (h : IsRestriction T U T₀ a b) (f : F₀) :
    Subtype.val '' T₀.faceSet f = T.faceSet (a f) := by
  ext s
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (h.faceMap_eq f x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, h.faceMap_eq f x⟩

/-- The faces of a restriction lie in the part. -/
theorem faceSet_subset (h : IsRestriction T U T₀ a b) (f : F₀) : T.faceSet (a f) ⊆ U := by
  rw [← h.image_faceSet f]
  rintro _ ⟨s, -, rfl⟩
  exact s.2

/-- A face of the triangulation that lies in the part is a face of the restriction. -/
theorem exists_face_eq (h : IsRestriction T U T₀ a b) {f : F} (hf : T.faceSet f ⊆ U) :
    ∃ f₀, a f₀ = f := by
  have hmem : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => by norm_num, ?_, fun i => by norm_num⟩
    norm_num
  let c : idealTriangle := ⟨_, hmem⟩
  have hc : ∀ i, 0 < (c : Fin 3 → ℝ) i := fun i => by
    change (0 : ℝ) < 1 / 3
    norm_num
  obtain ⟨f₀, x, hx⟩ := T₀.exists_faceMap_eq ⟨T.faceMap f c, hf ⟨c, rfl⟩⟩
  have h1 : T.faceMap f c = T.faceMap (a f₀) x := by
    rw [← h.faceMap_eq f₀ x, hx]
  exact ⟨f₀, (T.eq_of_faceMap_eq_of_pos hc h1).1.symm⟩

/-- The faces of a restriction are the faces of the triangulation that lie in the part. -/
theorem range_face (h : IsRestriction T U T₀ a b) : range a = {f | T.faceSet f ⊆ U} := by
  ext f
  constructor
  · rintro ⟨f₀, rfl⟩
    exact h.faceSet_subset f₀
  · intro hf
    exact h.exists_face_eq hf

/-- An edge of a restriction is the corresponding edge of the triangulation. -/
theorem image_edgeSet (h : IsRestriction T U T₀ a b) (e : E₀) :
    Subtype.val '' T₀.edgeSet e = T.edgeSet (b e) := by
  obtain ⟨f, k, rfl⟩ := T₀.side_surjective e
  rw [T₀.edgeSet_side, ← h.side_eq, T.edgeSet_side, image_image]
  exact image_congr fun x _ => h.faceMap_eq f x

/-- A point of the part lies on an edge of a restriction exactly when it lies on the
corresponding edge of the triangulation. -/
theorem mem_edgeSet_iff (h : IsRestriction T U T₀ a b) (s : U) (e : E₀) :
    s ∈ T₀.edgeSet e ↔ (s : S) ∈ T.edgeSet (b e) := by
  rw [← h.image_edgeSet e]
  exact ⟨fun hs => ⟨s, hs, rfl⟩, fun ⟨s', hs', hss'⟩ => Subtype.ext hss' ▸ hs'⟩

/-- A point of the part lies in a face of a restriction exactly when it lies in the
corresponding face of the triangulation. -/
theorem mem_faceSet_iff (h : IsRestriction T U T₀ a b) (s : U) (f : F₀) :
    s ∈ T₀.faceSet f ↔ (s : S) ∈ T.faceSet (a f) := by
  rw [← h.image_faceSet f]
  exact ⟨fun hs => ⟨s, hs, rfl⟩, fun ⟨s', hs', hss'⟩ => Subtype.ext hss' ▸ hs'⟩

/-- The edges of a restriction lie in the part. -/
theorem edgeSet_subset (h : IsRestriction T U T₀ a b) (e : E₀) : T.edgeSet (b e) ⊆ U := by
  rw [← h.image_edgeSet e]
  rintro _ ⟨s, -, rfl⟩
  exact s.2

/-- An edge of the triangulation that lies in an open and closed part is an edge of the
restriction to that part. -/
theorem exists_edge_eq (h : IsRestriction T U T₀ a b) (hU : IsClopen U) {e : E}
    (he : T.edgeSet e ⊆ U) : ∃ e₀, b e₀ = e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨f₀, rfl⟩ := h.exists_face_eq ((T.edgeSet_side_subset_iff hU f k).1 he)
  exact ⟨T₀.side f₀ k, (h.side_eq f₀ k).symm⟩

/-- The edges of a restriction to an open and closed part are the edges of the triangulation
that lie in the part. -/
theorem range_edge (h : IsRestriction T U T₀ a b) (hU : IsClopen U) :
    range b = {e | T.edgeSet e ⊆ U} := by
  ext e
  constructor
  · rintro ⟨e₀, rfl⟩
    exact h.edgeSet_subset e₀
  · intro he
    exact h.exists_edge_eq hU he

/-- An edge of a face outside the restriction is not an edge of the restriction to an open and
closed part. -/
theorem side_ne_edge (h : IsRestriction T U T₀ a b) (hU : IsClopen U) {f : F}
    (hf : f ∉ range a) (k : Fin 3) (e₀ : E₀) : T.side f k ≠ b e₀ := by
  intro he
  apply hf
  rw [h.range_face]
  exact (T.edgeSet_side_subset_iff hU f k).1 (he ▸ h.edgeSet_subset e₀)

/-- A restriction with its faces and its edges indexed by other sets is a restriction. -/
theorem reindexBoth {F₁ E₁ : Type*} (h : IsRestriction T U T₀ a b) (φ : F₁ ≃ F₀)
    (ψ : E₁ ≃ E₀) : IsRestriction T U (T₀.reindexBoth φ ψ) (a ∘ φ) (b ∘ ψ) where
  face_injective := h.face_injective.comp φ.injective
  edge_injective := h.edge_injective.comp ψ.injective
  side_eq f k := by
    rw [Function.comp_apply, Function.comp_apply, reindexBoth_side, Equiv.apply_symm_apply,
      h.side_eq]
  faceMap_eq f x := by
    rw [reindexBoth_faceMap, h.faceMap_eq]
    rfl

end IsRestriction

/-! ### The restriction to an open and closed set -/

section Restrict

variable (T : IdealTriangulation S F E) {U : Set S} (hU : IsClopen U)

/-- The label of a side of a face that lies in an open and closed set, among the edges that lie
in that set. -/
def restrictSide (f : {f : F // T.faceSet f ⊆ U}) (k : Fin 3) : {e : E // T.edgeSet e ⊆ U} :=
  ⟨T.side f.1 k, (T.edgeSet_side_subset_faceSet f.1 k).trans f.2⟩

/-- The characteristic maps of the faces that lie in a set, as a map to that set. -/
def restrictMap (p : (_ : {f : F // T.faceSet f ⊆ U}) × idealTriangle) : U :=
  ⟨T.faceMap p.1.1 p.2, p.1.2 ⟨p.2, rfl⟩⟩

include hU in
/-- The characteristic maps of the faces that lie in an open and closed set form a quotient map
onto that set. -/
theorem isQuotientMap_restrictMap : IsQuotientMap (T.restrictMap (U := U)) := by
  refine ⟨isCoinducing_iff.2 fun V => ?_, fun s => ?_⟩
  swap
  · obtain ⟨f, x, hx⟩ := T.exists_faceMap_eq s.1
    have hf : T.faceSet f ⊆ U := T.faceSet_subset_of_mem hU ⟨x, rfl⟩ (hx ▸ s.2)
    exact ⟨⟨⟨f, hf⟩, x⟩, Subtype.ext hx⟩
  · rw [isOpen_sigma_iff]
    constructor
    swap
    · intro hV f
      exact hV.preimage (Continuous.subtype_mk (T.continuous_faceMap f.1) _)
    · intro hV
      have h1 : IsOpen (Subtype.val '' V : Set S) := by
        rw [T.isOpen_iff_faceMap]
        intro f
        rcases T.faceSet_subset_or_subset_compl hU f with hf | hf
        · convert hV ⟨f, hf⟩ using 1
          ext x
          constructor
          · rintro ⟨s, hs, hsx⟩
            have : T.restrictMap (U := U) ⟨⟨f, hf⟩, x⟩ = s := Subtype.ext hsx.symm
            change T.restrictMap (U := U) ⟨⟨f, hf⟩, x⟩ ∈ V
            rw [this]
            exact hs
          · intro hx
            exact ⟨_, hx, rfl⟩
        · convert isOpen_empty using 1
          refine eq_empty_of_forall_notMem fun x => ?_
          rintro ⟨s, -, hsx⟩
          exact hf ⟨x, rfl⟩ (hsx ▸ s.2)
      have h2 : V = Subtype.val ⁻¹' (Subtype.val '' V : Set S) :=
        (preimage_image_eq V Subtype.val_injective).symm
      rw [h2]
      exact h1.preimage continuous_subtype_val

/-- Two points of faces that lie in a set have the same image exactly when they are equal or
glued. -/
theorem restrictMap_eq_iff (p q : (_ : {f : F // T.faceSet f ⊆ U}) × idealTriangle) :
    T.restrictMap p = T.restrictMap q ↔ p = q ∨ SideGlued (T.restrictSide (U := U)) p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  have h1 : T.restrictMap (U := U) ⟨f, x⟩ = T.restrictMap ⟨g, y⟩ ↔
      T.faceMap f.1 x = T.faceMap g.1 y := Subtype.ext_iff
  rw [h1, T.faceMap_eq_faceMap_iff]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨hfg, rfl⟩
      obtain rfl : f = g := Subtype.ext hfg
      rfl
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨k, l, hne, hs, rest⟩
      refine ⟨k, l, fun e => hne ?_, Subtype.ext hs, rest⟩
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨congrArg Subtype.val e.1, e.2⟩
    · rintro ⟨k, l, hne, hs, rest⟩
      refine ⟨k, l, fun e => hne ?_, congrArg Subtype.val hs, rest⟩
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨Subtype.ext e.1, e.2⟩

/-- The restriction of an ideal triangulation to an open and closed set `U`: the ideal
triangulation of `U` by the faces that lie in `U`, with its faces and edges indexed by the
faces and the edges that lie in `U`. -/
noncomputable def restrictClopen :
    IdealTriangulation U {f : F // T.faceSet f ⊆ U} {e : E // T.edgeSet e ⊆ U} where
  side := T.restrictSide
  finite_faces := haveI := T.finite_faces; inferInstance
  side_surjective e := by
    obtain ⟨f, k, h⟩ := T.side_surjective e.1
    have hf : T.faceSet f ⊆ U := (T.edgeSet_side_subset_iff hU f k).1 (h ▸ e.2)
    exact ⟨⟨f, hf⟩, k, Subtype.ext h⟩
  side_le_two p q r hpq hqr := by
    have h := T.side_le_two (p.1.1, p.2) (q.1.1, q.2) (r.1.1, r.2) (congrArg Subtype.val hpq)
      (congrArg Subtype.val hqr)
    have key : ∀ x y : {f : F // T.faceSet f ⊆ U} × Fin 3, (x.1.1, x.2) = (y.1.1, y.2) →
        x = y := fun x y hxy =>
      Prod.ext (Subtype.ext (Prod.mk.inj hxy).1) (Prod.mk.inj hxy).2
    rcases h with h | h | h
    · exact Or.inl (key _ _ h)
    · exact Or.inr (Or.inl (key _ _ h))
    · exact Or.inr (Or.inr (key _ _ h))
  toHomeomorph :=
    IdealRealization.homeomorphOfIsQuotientMap T.restrictMap (T.isQuotientMap_restrictMap hU)
      T.restrictMap_eq_iff

/-- The restriction to an open and closed set is a restriction. -/
theorem isRestriction_restrictClopen :
    IsRestriction T U (T.restrictClopen hU) Subtype.val Subtype.val where
  face_injective := Subtype.val_injective
  edge_injective := Subtype.val_injective
  side_eq _ _ := rfl
  faceMap_eq _ _ := rfl

end Restrict

/-- Along injections onto the faces and onto the edges that lie in an open and closed set, an
ideal triangulation has a restriction to that set. -/
theorem exists_isRestriction_of_range {F₀ E₀ : Type*} (T : IdealTriangulation S F E) {U : Set S}
    (hU : IsClopen U) {a : F₀ → F} {b : E₀ → E} (ha : Function.Injective a)
    (hb : Function.Injective b) (hra : range a = {f | T.faceSet f ⊆ U})
    (hrb : range b = {e | T.edgeSet e ⊆ U}) :
    ∃ T₀ : IdealTriangulation U F₀ E₀, IsRestriction T U T₀ a b := by
  have hfa : ∀ f₀, T.faceSet (a f₀) ⊆ U := fun f₀ => by
    have : a f₀ ∈ range a := mem_range_self f₀
    rw [hra] at this
    exact this
  have heb : ∀ e₀, T.edgeSet (b e₀) ⊆ U := fun e₀ => by
    have : b e₀ ∈ range b := mem_range_self e₀
    rw [hrb] at this
    exact this
  let φ : F₀ ≃ {f : F // T.faceSet f ⊆ U} :=
    Equiv.ofBijective (fun f₀ => ⟨a f₀, hfa f₀⟩)
      ⟨fun x y hxy => ha (congrArg Subtype.val hxy), fun f => by
        have hf : f.1 ∈ range a := by rw [hra]; exact f.2
        obtain ⟨f₀, hf₀⟩ := hf
        exact ⟨f₀, Subtype.ext hf₀⟩⟩
  let ψ : E₀ ≃ {e : E // T.edgeSet e ⊆ U} :=
    Equiv.ofBijective (fun e₀ => ⟨b e₀, heb e₀⟩)
      ⟨fun x y hxy => hb (congrArg Subtype.val hxy), fun e => by
        have he : e.1 ∈ range b := by rw [hrb]; exact e.2
        obtain ⟨e₀, he₀⟩ := he
        exact ⟨e₀, Subtype.ext he₀⟩⟩
  exact ⟨(T.restrictClopen hU).reindexBoth φ ψ,
    (T.isRestriction_restrictClopen hU).reindexBoth φ ψ⟩

/-- If an ideal triangulation of a surface has a restriction to an open and closed set, every
ideal triangulation of the surface has a restriction to that set with the same index sets: the
numbers of faces and of edges of an ideal triangulation depend only on the space. -/
theorem IsRestriction.exists_isRestriction {F₀ E₀ F' E' : Type*} {T : IdealTriangulation S F E}
    {U : Set S} {T₀ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E}
    (_h : IsRestriction T U T₀ a b) (hU : IsClopen U) (T' : IdealTriangulation S F' E') :
    ∃ (T₀' : IdealTriangulation U F₀ E₀) (a' : F₀ → F') (b' : E₀ → E'),
      IsRestriction T' U T₀' a' b' := by
  have := T₀.finite_faces
  have := T₀.finite_edges
  have := (T'.restrictClopen hU).finite_faces
  have := (T'.restrictClopen hU).finite_edges
  obtain ⟨φ⟩ := Finite.card_eq.1 (T₀.card_faces_eq_card_faces (T'.restrictClopen hU))
  obtain ⟨ψ⟩ := Finite.card_eq.1 (T₀.card_edges_eq_card_edges (T'.restrictClopen hU))
  exact ⟨(T'.restrictClopen hU).reindexBoth φ ψ, _, _,
    (T'.isRestriction_restrictClopen hU).reindexBoth φ ψ⟩

end IdealTriangulation

end Surface
