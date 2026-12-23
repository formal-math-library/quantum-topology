/-
The edges of glued tetrahedra as curves in the triangulated space.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.RelativeModular.Spherical.HTriangulation

/-!
# The curves of the edges of an H-triangulation

A point inside an edge of glued tetrahedra lies on no other edge, so two curves along edges that
meet at such a point are one curve or its reverse.  At every vertex of an H-triangulation two
curves along edges of the link start.

## Main results

* `SpineCalculus.edge_eq_of_edgePath_eq`: an interior point determines the edge.
* `SpineCalculus.IsLinkCurve.eq_or_eq_symm`: two link curves through an interior point.
* `SpineCalculus.IsLinkCurve.ncard_start`: two link curves start at every vertex.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, ¬ T.ideal t a)

/-- Glued edges have the same curve. -/
theorem edgePath_perm (f : T.Face) {a b : Fin 4} (ha : a ≠ (T.side (f, false)).2)
    (hb : b ≠ (T.side (f, false)).2) (r : I) :
    edgePath T hI (T.side (f, true)).1 (T.perm f a) (T.perm f b) r =
      edgePath T hI (T.side (f, false)).1 a b r := by
  refine (congrArg T.homeo (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩)).symm
  · show (1 - (r : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) _ + (r : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) _ = 0
    rw [Pi.single_eq_of_ne ha.symm, Pi.single_eq_of_ne hb.symm, mul_zero, mul_zero, add_zero]
  · funext c
    simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Reversing the ends of an edge reverses its curve. -/
theorem edgePath_symm (t : T.Tet) (a b : Fin 4) (r : I) :
    edgePath T hI t b a r = edgePath T hI t a b (unitInterval.symm r) :=
  congrArg (point T hI t) (Subtype.ext (funext fun i => by
    simp only [unitInterval.coe_symm_eq]
    ring))

/-- The barycentric coordinates of a point on the edge from `a` to `b` of a tetrahedron. -/
def segmentPoint (t : T.Tet) (a b : Fin 4) (r : I) : TuraevViro.truncatedTetrahedron (T.ideal t) :=
  ⟨fun i => (1 - (r : ℝ)) * (Pi.single a 1 : Fin 4 → ℝ) i +
      (r : ℝ) * (Pi.single b 1 : Fin 4 → ℝ) i,
    (⟨_, convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
      (sub_nonneg.2 r.2.2) r.2.1 (by ring)⟩ : stdSimplex ℝ (Fin 4)).2,
    fun c hc => absurd hc (hI t c)⟩

/-- The curve of an edge is the map of the tetrahedron on the points of the edge. -/
theorem edgePath_eq (t : T.Tet) (a b : Fin 4) (r : I) :
    edgePath T hI t a b r = T.tetrahedronMap t (segmentPoint hI t a b r) :=
  rfl

/-- The coordinates of an end and of a point inside an edge. -/
theorem filter_segmentPoint (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) (r : I) :
    (Finset.univ.filter fun i => (segmentPoint hI t a b r : Fin 4 → ℝ) i ≠ 0) =
      if r = 0 then {a} else if r = 1 then {b} else {a, b} := by
  ext i
  split_ifs with h0 h1
  · subst h0; simp [segmentPoint, Pi.single_apply]
  · subst h1; simp [segmentPoint, Pi.single_apply]
  · have h0' : (r : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
    have h1' : 1 - (r : ℝ) ≠ 0 := fun e => h1 (Subtype.ext (sub_eq_zero.1 e).symm)
    rcases eq_or_ne i a with rfl | hia <;> rcases eq_or_ne i b with rfl | hib <;>
      simp_all [segmentPoint, Pi.single_apply]

/-- A point off all but two coordinates is on their edge. -/
theorem exists_segmentPoint_eq {t : T.Tet} {a b : Fin 4} (hab : a ≠ b)
    (x : TuraevViro.truncatedTetrahedron (T.ideal t))
    (hx : ∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0) : ∃ r, segmentPoint hI t a b r = x := by
  have hb : (x : Fin 4 → ℝ) b ∈ I := mem_Icc_of_mem_stdSimplex x.2.1 b
  refine ⟨⟨_, hb⟩, Subtype.ext (funext fun c => ?_)⟩
  have hsum : (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b = 1 := by
    rw [← Finset.sum_pair hab, Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact hx c hc.1 hc.2]
    exact x.2.1.2
  rcases eq_or_ne c a with rfl | hca
  · simp [segmentPoint, hab]
    linarith
  rcases eq_or_ne c b with rfl | hcb
  · simp [segmentPoint, hca]
  · simp [segmentPoint, hca, hcb, hx c hca hcb]

/-- Two equal pairs of labels have the same members in some order. -/
theorem eq_or_swap_of_pair_eq : ∀ a b c d : Fin 4, a ≠ b → ({a, b} : Finset (Fin 4)) = {c, d} →
    c = a ∧ d = b ∨ c = b ∧ d = a := by
  decide

/-- The curves along the two orders of the ends of an edge of a tetrahedron. -/
def edgeCurves (t : T.Tet) (s : TetEdge) : Set (I → M) :=
  {γ | ∃ a b, s.1 = {a, b} ∧ γ = fun r => edgePath T hI t a b r}

/-- Glued edges have the same curves. -/
theorem edgeCurves_eq_of_edge_eq {t t' : T.Tet} {s s' : TetEdge}
    (h : T.edge t s = T.edge t' s') : edgeCurves hI t s = edgeCurves hI t' s' := by
  have step : ∀ x y, T.EdgeStep x y → edgeCurves hI x.1 x.2 = edgeCurves hI y.1 y.2 := by
    rintro ⟨u, w⟩ ⟨u', w'⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    subst h1 h3
    have hne : ∀ a ∈ w.1, a ≠ (T.side (f, false)).2 := fun a ha e => h2 (e ▸ ha)
    ext γ
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨T.perm f a, T.perm f b, ?_, funext fun r => (edgePath_perm hI f
        (hne a (hab ▸ by simp)) (hne b (hab ▸ by simp)) r).symm⟩
      rw [h4, hab, Finset.image_insert, Finset.image_singleton]
    · rintro ⟨a, b, hab, rfl⟩
      obtain ⟨a', rfl⟩ := (T.perm f).surjective a
      obtain ⟨b', rfl⟩ := (T.perm f).surjective b
      have hs : w.1 = {a', b'} := Finset.image_injective (T.perm f).injective (by
        rw [← h4, hab, Finset.image_insert, Finset.image_singleton])
      exact ⟨a', b', hs, funext fun r => edgePath_perm hI f
        (hne a' (hs ▸ by simp)) (hne b' (hs ▸ by simp)) r⟩
  have key : ∀ x y, Relation.EqvGen T.EdgeStep x y →
      edgeCurves hI x.1 x.2 = edgeCurves hI y.1 y.2 := fun x y hxy => by
    induction hxy with
    | rel x y hxy => exact step x y hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eq.1 h)

open Classical in
/-- The edge on which a point of a tetrahedron lies inside, if it lies inside one. -/
def insideEdge (p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) : Option T.Edge :=
  if h : (Finset.univ.filter fun a => (p.2 : Fin 4 → ℝ) a ≠ 0).card = 2 then
    some (T.edge p.1 ⟨_, h⟩) else none

/-- Equal points lie inside one edge or both inside none. -/
theorem insideEdge_eq_of_eq {p q : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)}
    (h : T.tetrahedronMap p.1 p.2 = T.tetrahedronMap q.1 q.2) : insideEdge p = insideEdge q := by
  classical
  have step : ∀ p q, GlueStep T.side T.perm T.ideal p q → insideEdge p = insideEdge q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    have hs : (Finset.univ.filter fun a => (y : Fin 4 → ℝ) a ≠ 0) =
        (Finset.univ.filter fun a => (x : Fin 4 → ℝ) a ≠ 0).image (T.perm f) := by
      ext a
      obtain ⟨b, rfl⟩ := (T.perm f).surjective a
      simp [h4]
    unfold insideEdge
    by_cases hx : (Finset.univ.filter fun a => (x : Fin 4 → ℝ) a ≠ 0).card = 2
    · rw [dif_pos hx, dif_pos (by
        dsimp only
        rw [hs, Finset.card_image_of_injective _ (T.perm f).injective, hx])]
      refine congrArg some (Quot.sound ⟨f, rfl, ?_, rfl, hs⟩)
      simp [h2]
    · rw [dif_neg hx, dif_neg]
      dsimp only
      rwa [hs, Finset.card_image_of_injective _ (T.perm f).injective]
  have key : ∀ p q, Relation.EqvGen (GlueStep T.side T.perm T.ideal) p q →
      insideEdge p = insideEdge q := fun p q hpq => by
    induction hpq with
    | rel x y hxy => exact step x y hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eq.1 (T.homeo.injective h))

/-- The edge inside which a point between the ends of an edge lies is that edge. -/
theorem insideEdge_segmentPoint (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) (r : I) :
    insideEdge (⟨t, segmentPoint hI t a b r⟩ :
        Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) =
      if r = 0 ∨ r = 1 then none else some (T.edge t ⟨{a, b}, Finset.card_pair hab⟩) := by
  classical
  simp only [insideEdge, filter_segmentPoint hI t hab r]
  by_cases h0 : r = 0
  · rw [if_pos (Or.inl h0), dif_neg]
    simp [h0]
  by_cases h1 : r = 1
  · rw [if_pos (Or.inr h1), dif_neg]
    simp [h1]
  rw [if_neg (not_or.2 ⟨h0, h1⟩), dif_pos (by simp [h0, h1, Finset.card_pair hab])]
  simp [h0, h1]

/-- A point inside an edge lies on no other edge. -/
theorem edge_eq_of_edgePath_eq {t t' : T.Tet} {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b')
    {r r' : I} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (h : edgePath T hI t a b r = edgePath T hI t' a' b' r') :
    T.edge t ⟨{a, b}, Finset.card_pair hab⟩ = T.edge t' ⟨{a', b'}, Finset.card_pair hab'⟩ ∧
      r' ≠ 0 ∧ r' ≠ 1 := by
  have hk := insideEdge_eq_of_eq (p := ⟨t, segmentPoint hI t a b r⟩)
    (q := ⟨t', segmentPoint hI t' a' b' r'⟩) h
  rw [insideEdge_segmentPoint hI t hab, insideEdge_segmentPoint hI t' hab',
    if_neg (not_or.2 ⟨hr0, hr1⟩)] at hk
  split_ifs at hk with h'
  exact ⟨Option.some.inj hk, not_or.1 h'⟩

/-- Edges with a curve in common are equal. -/
theorem edge_eq_of_mem_edgeCurves {t t' : T.Tet} {s s' : TetEdge} {γ : I → M}
    (h : γ ∈ edgeCurves hI t s) (h' : γ ∈ edgeCurves hI t' s') : T.edge t s = T.edge t' s' := by
  obtain ⟨a, b, hs, rfl⟩ := h
  obtain ⟨a', b', hs', hh⟩ := h'
  obtain ⟨s, hs2⟩ := s
  obtain ⟨s', hs2'⟩ := s'
  dsimp only at hs hs'
  subst hs hs'
  have hab : a ≠ b := fun e => by simp [e] at hs2
  have hab' : a' ≠ b' := fun e => by simp [e] at hs2'
  exact (edge_eq_of_edgePath_eq hI hab hab' (r := ⟨1 / 2, by norm_num, by norm_num⟩)
    (r' := ⟨1 / 2, by norm_num, by norm_num⟩) (fun e => by simpa using congrArg Subtype.val e)
    (fun e => by simpa using congrArg Subtype.val e) (congrFun hh _)).1

variable {L : Set M} (H : HTriangulation M L)

/-- A curve along an edge of the link, in one of its two directions. -/
def IsLinkCurve (γ : I → M) : Prop :=
  ∃ (t : H.tri.Tet) (s : TetEdge),
    H.tri.edge t s ∈ H.linkEdges ∧ γ ∈ edgeCurves H.quasiRegular.1 t s

variable {H} {γ γ' : I → M}

/-- A curve along an edge is injective. -/
theorem IsLinkCurve.injective (h : IsLinkCurve H γ) : Function.Injective γ := by
  obtain ⟨t, ⟨s, hs2⟩, -, a, b, hs, rfl⟩ := h
  dsimp only at hs
  subst hs
  have hab : a ≠ b := fun e => by simp [e] at hs2
  intro r r' hrr
  have := congrArg (fun x : TuraevViro.truncatedTetrahedron (H.tri.ideal t) => (x : Fin 4 → ℝ) b)
    (H.quasiRegular.2 t (a₁ := segmentPoint H.quasiRegular.1 t a b r) hrr)
  exact Subtype.ext (by simpa [segmentPoint, hab.symm] using this)

/-- The reverse of a link curve is one. -/
theorem IsLinkCurve.symm (h : IsLinkCurve H γ) : IsLinkCurve H (γ ∘ unitInterval.symm) := by
  obtain ⟨t, s, hL, a, b, hs, rfl⟩ := h
  exact ⟨t, s, hL, b, a, hs.trans (Finset.pair_comm a b),
    funext fun r => (edgePath_symm _ t a b r).symm⟩

/-- The points of a link curve are in the link. -/
theorem IsLinkCurve.mem (h : IsLinkCurve H γ) (r : I) : γ r ∈ L := by
  obtain ⟨t, s, hL, a, b, hs, rfl⟩ := h
  refine H.union_edges.subset (mem_biUnion hL
    ⟨t, s, segmentPoint H.quasiRegular.1 t a b r, rfl, fun c hc => ?_, rfl⟩)
  rw [hs] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  simp [segmentPoint, hc.1, hc.2]

/-- A point of an edge set is on a curve along the edge. -/
theorem exists_mem_edgeCurves_of_mem_edgeSet {e : H.tri.Edge} {p : M} (hp : p ∈ H.tri.edgeSet e) :
    ∃ t s, H.tri.edge t s = e ∧ ∃ γ ∈ edgeCurves H.quasiRegular.1 t s, p ∈ range γ := by
  obtain ⟨t, s, x, hte, hx, rfl⟩ := hp
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
  obtain ⟨r, hr⟩ := exists_segmentPoint_eq H.quasiRegular.1 hab x fun c hca hcb =>
    hx c (by rw [hs]; simp [hca, hcb])
  exact ⟨t, s, hte, _, ⟨a, b, hs, rfl⟩, r, congrArg (H.tri.tetrahedronMap t) hr⟩

/-- A point of the link is on a link curve. -/
theorem exists_isLinkCurve_of_mem (H : HTriangulation M L) {p : M} (hp : p ∈ L) :
    ∃ γ, IsLinkCurve H γ ∧ p ∈ range γ := by
  obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 (H.union_edges.symm.subset hp)
  obtain ⟨t, s, hte, γ, hγ, hr⟩ := exists_mem_edgeCurves_of_mem_edgeSet hpe
  exact ⟨γ, ⟨t, s, hte.symm ▸ he, hγ⟩, hr⟩

/-- Two link curves through a point inside one of them are equal or reverse to each other. -/
theorem IsLinkCurve.eq_or_eq_symm (h : IsLinkCurve H γ) (h' : IsLinkCurve H γ') {r r' : I}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (he : γ r = γ' r') :
    γ' = γ ∨ γ' = γ ∘ unitInterval.symm := by
  obtain ⟨t, ⟨s, hs2⟩, -, a, b, hs, rfl⟩ := h
  obtain ⟨t', ⟨s', hs2'⟩, -, a', b', hs', rfl⟩ := h'
  dsimp only at hs hs'
  subst hs hs'
  have hab : a ≠ b := fun e => by simp [e] at hs2
  have hab' : a' ≠ b' := fun e => by simp [e] at hs2'
  obtain ⟨c, d, hcd, hγ⟩ :=
    (edgeCurves_eq_of_edge_eq _
      (edge_eq_of_edgePath_eq H.quasiRegular.1 hab hab' hr0 hr1 he).1).symm.subset
      ⟨a', b', rfl, rfl⟩
  rcases eq_or_swap_of_pair_eq a b c d hab hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hγ
  · exact Or.inr (hγ.trans (funext fun u => edgePath_symm _ t _ _ u))

/-- The vertices are ends of the link curves through them. -/
theorem IsLinkCurve.eq_zero_or_one (h : IsLinkCurve H γ) {t : H.tri.Tet} {a : Fin 4} {r : I}
    (hr : γ r = corner H.tri H.quasiRegular.1 t a) : r = 0 ∨ r = 1 := by
  by_contra hcon
  obtain ⟨hr0, hr1⟩ := not_or.1 hcon
  obtain ⟨t', ⟨s, hs2⟩, -, a', b', hs, rfl⟩ := h
  dsimp only at hs
  subst hs
  obtain ⟨c, hc⟩ := exists_ne a
  exact (edge_eq_of_edgePath_eq H.quasiRegular.1 (fun e => by simp [e] at hs2) hc.symm hr0 hr1
    (hr.trans (edgePath H.tri H.quasiRegular.1 t a c).source.symm)).2.1 rfl

/-- At every vertex two link curves start. -/
theorem IsLinkCurve.ncard_start (t : H.tri.Tet) (a : Fin 4) :
    {γ | IsLinkCurve H γ ∧ γ 0 = corner H.tri H.quasiRegular.1 t a}.ncard = 2 := by
  have h2 := H.two_edges t a ⟨Pi.single a 1, single_mem_stdSimplex ℝ a,
    fun c hc => absurd hc (H.quasiRegular.1 t c)⟩ rfl
  rw [← h2]
  refine ncard_congr
    (fun γ hγ => H.tri.edge (hγ.1.choose) (hγ.1.choose_spec.choose))
    (fun γ hγ => ?_) (fun γ γ' hγ hγ' he => ?_) fun e he => ?_
  · obtain ⟨hL, a', b', hs, hh⟩ := hγ.1.choose_spec.choose_spec
    refine ⟨hL, _, _, segmentPoint H.quasiRegular.1 _ a' b' 0, rfl, fun c hc => ?_,
      (congrFun hh 0).symm.trans hγ.2⟩
    rw [hs] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [segmentPoint, hc.1]
  · obtain ⟨-, c, d, hcd, hh⟩ := hγ.1.choose_spec.choose_spec
    obtain ⟨c', d', hcd', hh'⟩ :=
      (edgeCurves_eq_of_edge_eq _ he).symm.subset hγ'.1.choose_spec.choose_spec.2
    have hne : c ≠ d := fun e => by
      have := (hγ.1.choose_spec.choose).2
      rw [hcd, e] at this
      simp at this
    rcases eq_or_swap_of_pair_eq c d c' d' hne (hcd.symm.trans hcd') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh.trans hh'.symm
    · exfalso
      have h1 : γ 1 = γ' 0 := by
        rw [congrFun hh 1, congrFun hh' 0, edgePath_symm, unitInterval.symm_one]
      exact zero_ne_one (hγ.1.injective (hγ.2.trans (h1.trans hγ'.2).symm))
  · obtain ⟨heL, hpe⟩ := he
    obtain ⟨t', s', hte, γ, hγ, r, hr⟩ := exists_mem_edgeCurves_of_mem_edgeSet hpe
    obtain ⟨a', b', hs', rfl⟩ := hγ
    have h0 : IsLinkCurve H (fun r => edgePath H.tri H.quasiRegular.1 t' a' b' r) :=
      ⟨t', s', hte.symm ▸ heL, a', b', hs', rfl⟩
    obtain ⟨γ, hγ, hγs⟩ : ∃ γ, (IsLinkCurve H γ ∧ γ 0 = corner H.tri H.quasiRegular.1 t a) ∧
        γ ∈ edgeCurves H.quasiRegular.1 t' s' := by
      rcases h0.eq_zero_or_one hr with rfl | rfl
      · exact ⟨_, ⟨h0, hr⟩, a', b', hs', rfl⟩
      · exact ⟨_, ⟨h0.symm, by rw [Function.comp_apply, unitInterval.symm_zero]; exact hr⟩, b', a',
          hs'.trans (Finset.pair_comm a' b'), funext fun u => (edgePath_symm _ t' a' b' u).symm⟩
    exact ⟨γ, hγ, (edge_eq_of_mem_edgeCurves _ hγ.1.choose_spec.choose_spec.2 hγs).trans hte⟩

end SpineCalculus
