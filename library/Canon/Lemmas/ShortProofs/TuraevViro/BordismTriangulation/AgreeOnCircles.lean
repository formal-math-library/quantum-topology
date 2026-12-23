/-
Triangulations of two surfaces that agree on their common circles.
-/
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Triangulated surfaces that agree on the circles

Two surfaces out of the empty manifold with the same outgoing end `N` are the source and the
target of a triangulated cobordism only if their triangulations cut the circles of `N` in the same
way, with the same order of the vertices, and share no simplex away from the circles.  These
conditions are stated here in terms of the barycentric coordinates of the points of the circles.

## Main definitions

* `TuraevViro.SurfaceTriangulation.OnCircles T a`: the simplex `a` lies on the circles.
* `TuraevViro.SurfaceTriangulation.IsChordFree T`: every simplex with all vertices on the circles
  lies on the circles.
* `TuraevViro.SurfaceTriangulation.IsCircleMap T T' φ`: the increasing map `φ` of the vertices on
  the circles keeps the barycentric coordinates of every point of the circles.
* `TuraevViro.SurfaceTriangulation.AgreeOnCircles T T'`: there is such a map.
* `TuraevViro.SurfaceTriangulation.HaveNoCommonChord T T'`: no simplex off the circles is carried
  by such a map to a simplex of the other surface.

## Main results

* `TuraevViro.SurfaceTriangulation.IsCircleMap.eqOn`: the map is unique on the circles.
* `TuraevViro.SurfaceTriangulation.AgreeOnCircles.refl`, `symm`, `trans`.
* `TuraevViro.SurfaceTriangulation.IsChordFree.haveNoCommonChord`: a chord-free triangulation has
  no common chord with any other.
-/

noncomputable section

namespace TuraevViro.SurfaceTriangulation

open BordismB

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' S'' : BordismB (ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {T'' : SurfaceTriangulation reversed S'' p}

/-- The point with barycentric coordinates `x` is the point `y` of the circles. -/
def IsCirclePoint (T : SurfaceTriangulation reversed S p)
    (x : stdSimplex ℝ (Fin T.triangulation.numVertices)) (y : N.carrier) : Prop :=
  ∃ hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization,
    T.triangulation.toHomeomorph ⟨_, hx⟩ = S.outCollar (⟨0, le_rfl⟩, y)

/-- The simplex `a` lies on the circles: a point of the circles has positive coordinates at all
its vertices. -/
def OnCircles (T : SurfaceTriangulation reversed S p)
    (a : Finset (Fin T.triangulation.numVertices)) : Prop :=
  ∃ x y, T.IsCirclePoint x y ∧
    ∀ v ∈ a, 0 < (x : Fin T.triangulation.numVertices → ℝ) v

/-- Every simplex with all vertices on the circles lies on the circles. -/
def IsChordFree (T : SurfaceTriangulation reversed S p) : Prop :=
  ∀ a ∈ T.triangulation.faces, (∀ v ∈ a, T.OnCircles {v}) → T.OnCircles a

/-- The map `φ` increases on the vertices on the circles and carries the barycentric coordinates
of a point of the circles in the first surface to those of the same point in the second. -/
def IsCircleMap (T : SurfaceTriangulation reversed S p) (T' : SurfaceTriangulation reversed S' p)
    (φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices) : Prop :=
  StrictMonoOn φ {v | T.OnCircles {v}} ∧
    ∀ x y, T.IsCirclePoint x y → T'.IsCirclePoint (stdSimplex.map φ x) y

/-- The two triangulations cut the circles in the same way and number their vertices there in
the same order; without circles there is no condition. -/
def AgreeOnCircles (T : SurfaceTriangulation reversed S p)
    (T' : SurfaceTriangulation reversed S' p) : Prop :=
  Nonempty N.carrier → ∃ φ, IsCircleMap T T' φ

/-- The two triangulations have no simplex on the same vertices of the circles other than the
simplices of the circles. -/
def HaveNoCommonChord (T : SurfaceTriangulation reversed S p)
    (T' : SurfaceTriangulation reversed S' p) : Prop :=
  ∀ φ, IsCircleMap T T' φ → ∀ a ∈ T.triangulation.faces, (∀ v ∈ a, T.OnCircles {v}) →
    a.image φ ∈ T'.triangulation.faces → T.OnCircles a

theorem IsCirclePoint.unique {x x' : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    {y : N.carrier} (h : T.IsCirclePoint x y) (h' : T.IsCirclePoint x' y) : x = x' := by
  obtain ⟨hx, he⟩ := h
  obtain ⟨hx', he'⟩ := h'
  have := congrArg Subtype.val (T.triangulation.toHomeomorph.injective (he.trans he'.symm))
  exact Subtype.ext this

theorem exists_isCirclePoint (T : SurfaceTriangulation reversed S p) (y : N.carrier) :
    ∃ x, T.IsCirclePoint x y := by
  obtain ⟨⟨z, hz⟩, he⟩ :=
    T.triangulation.toHomeomorph.surjective (S.outCollar (⟨0, le_rfl⟩, y))
  obtain ⟨s, -, hzs⟩ := Set.mem_iUnion₂.1 hz
  exact ⟨⟨z, hzs.1⟩, hz, he⟩

theorem nonempty_vertices (T : SurfaceTriangulation reversed S p) (y : N.carrier) :
    Nonempty (Fin T.triangulation.numVertices) := by
  obtain ⟨x, -⟩ := T.exists_isCirclePoint y
  by_contra hne
  rw [not_nonempty_iff] at hne
  exact one_ne_zero (x.2.2.symm.trans (by rw [Finset.univ_eq_empty, Finset.sum_empty]))

theorem IsCirclePoint.onCircles_singleton
    {x : stdSimplex ℝ (Fin T.triangulation.numVertices)} {y : N.carrier}
    (h : T.IsCirclePoint x y) {v : Fin T.triangulation.numVertices}
    (hv : 0 < (x : Fin T.triangulation.numVertices → ℝ) v) : T.OnCircles {v} :=
  ⟨x, y, h, fun _ hw => Finset.mem_singleton.1 hw ▸ hv⟩

/-- The image of a vertex with positive coordinate has positive coordinate. -/
theorem map_pos {n n' : ℕ} (φ : Fin n → Fin n') (x : stdSimplex ℝ (Fin n)) {v : Fin n}
    (hv : 0 < (x : Fin n → ℝ) v) :
    0 < (stdSimplex.map φ x : Fin n' → ℝ) (φ v) := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_pos' (fun w _ => x.2.1 w) ⟨v, by simp, hv⟩

/-- A vertex with positive coordinate in the image is the image of one. -/
theorem exists_pos_of_map_pos {n n' : ℕ} (φ : Fin n → Fin n') (x : stdSimplex ℝ (Fin n))
    {v' : Fin n'} (hv : 0 < (stdSimplex.map φ x : Fin n' → ℝ) v') :
    ∃ v, φ v = v' ∧ 0 < (x : Fin n → ℝ) v := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at hv
  by_contra! h
  refine hv.not_ge (Finset.sum_nonpos fun v hv' => ?_)
  exact h v (Finset.mem_filter.1 hv').2

/-- Two maps of vertices that agree where a point has positive coordinates carry it alike. -/
theorem map_congr {n n' : ℕ} {φ ψ : Fin n → Fin n'} (x : stdSimplex ℝ (Fin n))
    (h : ∀ v, 0 < (x : Fin n → ℝ) v → φ v = ψ v) : stdSimplex.map φ x = stdSimplex.map ψ x := by
  classical
  ext v'
  show (stdSimplex.map φ x : Fin n' → ℝ) v' = (stdSimplex.map ψ x : Fin n' → ℝ) v'
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases (x.2.1 v).lt_or_eq with hv | hv
  · rw [h v hv]
  · have hv' : x v = 0 := hv.symm
    rw [hv', ite_self, ite_self]

namespace IsCircleMap

variable {φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
  {φ' : Fin T'.triangulation.numVertices → Fin T''.triangulation.numVertices}

theorem onCircles_image (h : IsCircleMap T T' φ) {a : Finset (Fin T.triangulation.numVertices)}
    (ha : T.OnCircles a) : T'.OnCircles (a.image φ) := by
  obtain ⟨x, y, hxy, hpos⟩ := ha
  refine ⟨_, y, h.2 x y hxy, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact map_pos φ x (hpos v hv)

theorem mapsTo (h : IsCircleMap T T' φ) :
    Set.MapsTo φ {v | T.OnCircles {v}} {v | T'.OnCircles {v}} := fun v hv => by
  simpa using h.onCircles_image hv

theorem exists_preimage (h : IsCircleMap T T' φ) {a' : Finset (Fin T'.triangulation.numVertices)}
    (ha : T'.OnCircles a') : ∃ a, T.OnCircles a ∧ a.image φ = a' := by
  obtain ⟨x', y, hxy, hpos⟩ := ha
  obtain ⟨x, hx⟩ := T.exists_isCirclePoint y
  obtain rfl : stdSimplex.map φ x = x' := (h.2 x y hx).unique hxy
  choose g hg using fun w : a' => exists_pos_of_map_pos φ x (hpos w.1 w.2)
  refine ⟨a'.attach.image g, ⟨x, y, hx, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hg w).2
  · ext w
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, he⟩ => he ▸ hu ▸ (hg u).1 ▸ u.2,
      fun hw => ⟨_, ⟨⟨w, hw⟩, rfl⟩, (hg ⟨w, hw⟩).1⟩⟩

theorem surjOn (h : IsCircleMap T T' φ) :
    Set.SurjOn φ {v | T.OnCircles {v}} {v | T'.OnCircles {v}} := fun v' hv' => by
  obtain ⟨a, ⟨x, y, hxy, hpos⟩, ha⟩ := h.exists_preimage hv'
  obtain ⟨v, hv, he⟩ := Finset.mem_image.1 (ha.symm ▸ Finset.mem_singleton_self v' :
    v' ∈ a.image φ)
  exact ⟨v, hxy.onCircles_singleton (hpos v hv), he⟩

theorem id (T : SurfaceTriangulation reversed S p) : IsCircleMap T T _root_.id :=
  ⟨strictMonoOn_id, fun x _ h => by rwa [stdSimplex.map_id_apply]⟩

theorem comp (h : IsCircleMap T T' φ) (h' : IsCircleMap T' T'' φ') :
    IsCircleMap T T'' (φ' ∘ φ) :=
  ⟨h'.1.comp h.1 h.mapsTo, fun x y hxy => by
    rw [← stdSimplex.map_comp_apply]
    exact h'.2 _ y (h.2 x y hxy)⟩

/-- The circle map is unique on the circles. -/
theorem eqOn (h : IsCircleMap T T' φ)
    {ψ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices}
    (h' : IsCircleMap T T' ψ) : Set.EqOn φ ψ {v | T.OnCircles {v}} := by
  intro v hv
  have key : ∀ χ, IsCircleMap T T' χ →
      Set.range ({v | T.OnCircles {v}}.domRestrict χ) = {v | T'.OnCircles {v}} := fun χ hχ => by
    rw [Set.range_domRestrict]
    exact hχ.surjOn.image_eq_of_mapsTo hχ.mapsTo
  exact congrFun (((strictMono_domRestrict.2 h.1).range_inj
    (strictMono_domRestrict.2 h'.1)) |>.1 ((key φ h).trans (key ψ h').symm)) ⟨v, hv⟩

/-- A circle map has an inverse. -/
theorem exists_inverse (h : IsCircleMap T T' φ) [Nonempty (Fin T.triangulation.numVertices)] :
    ∃ ψ, IsCircleMap T' T ψ ∧ Set.LeftInvOn ψ φ {v | T.OnCircles {v}} := by
  have hinj := h.1.injOn
  refine ⟨Function.invFunOn φ {v | T.OnCircles {v}}, ⟨?_, fun x' y hxy => ?_⟩,
    hinj.leftInvOn_invFunOn⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := h.surjOn ha
    obtain ⟨b', hb', rfl⟩ := h.surjOn hb
    rw [hinj.leftInvOn_invFunOn ha', hinj.leftInvOn_invFunOn hb']
    exact (h.1.lt_iff_lt ha' hb').1 hab
  · obtain ⟨x, hx⟩ := T.exists_isCirclePoint y
    obtain rfl := (h.2 x y hx).unique hxy
    rw [stdSimplex.map_comp_apply, map_congr (ψ := _root_.id) x fun v hv => ?_,
      stdSimplex.map_id_apply]
    · exact hx
    · exact hinj.leftInvOn_invFunOn (hx.onCircles_singleton hv)

end IsCircleMap

theorem AgreeOnCircles.refl (T : SurfaceTriangulation reversed S p) : T.AgreeOnCircles T :=
  fun _ => ⟨_, IsCircleMap.id T⟩

theorem AgreeOnCircles.trans (h : T.AgreeOnCircles T') (h' : T'.AgreeOnCircles T'') :
    T.AgreeOnCircles T'' :=
  fun hN => ⟨_, (h hN).choose_spec.comp (h' hN).choose_spec⟩

theorem AgreeOnCircles.symm (h : T.AgreeOnCircles T') : T'.AgreeOnCircles T := by
  intro hN
  have := T.nonempty_vertices hN.some
  obtain ⟨φ, hφ⟩ := h hN
  obtain ⟨ψ, hψ, -⟩ := hφ.exists_inverse
  exact ⟨ψ, hψ⟩

/-- A chord-free triangulation has no common chord with any other. -/
theorem IsChordFree.haveNoCommonChord (h : T.IsChordFree) : T.HaveNoCommonChord T' :=
  fun _ _ a ha hv _ => h a ha hv

theorem HaveNoCommonChord.symm (h : T.HaveNoCommonChord T') (hT : T.AgreeOnCircles T') :
    T'.HaveNoCommonChord T := by
  classical
  intro ψ hψ a ha hv himg
  obtain ⟨w₀, hw₀⟩ := T'.triangulation.nonempty_of_mem a ha
  obtain ⟨_, y, -⟩ := hv w₀ hw₀
  obtain ⟨φ, hφ⟩ := hT ⟨y⟩
  have hfix : ∀ w ∈ a, φ (ψ w) = w := fun w hw =>
    (hψ.comp hφ).eqOn (IsCircleMap.id T') (hv w hw)
  have hback : (a.image ψ).image φ = a := by
    rw [Finset.image_image]
    exact (Finset.image_congr fun w hw => hfix w hw).trans Finset.image_id
  have key := h φ hφ (a.image ψ) himg (fun v hv' => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    exact hψ.mapsTo (hv w hw)) (hback.symm ▸ ha)
  exact hback ▸ hφ.onCircles_image key

theorem IsChordFree.haveNoCommonChord_right (h : T'.IsChordFree) : T.HaveNoCommonChord T' :=
  fun φ hφ a ha hv himg => by
    obtain ⟨w₀, hw₀⟩ := T.triangulation.nonempty_of_mem a ha
    have : Nonempty (Fin T.triangulation.numVertices) := ⟨w₀⟩
    obtain ⟨ψ, hψ, hinv⟩ := hφ.exists_inverse
    have hback : (a.image φ).image ψ = a := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun w hw => hinv (hv w hw)).trans Finset.image_id
    refine hback ▸ hψ.onCircles_image (h _ himg fun v' hv' => ?_)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    exact hφ.mapsTo (hv w hw)

end TuraevViro.SurfaceTriangulation
